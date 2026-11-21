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

/-! The scalar contradiction of the AB/EF route Rmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,3,9) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht14 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1298235891/2761000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5214749611101/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5214749611101/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (5,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(1,[245, 579]), (-1,[257, 459]), (-1,[259, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [0, 30, 25], ⟨579, false, (56841/200000)⟩⟩, ⟨.polynomial 1, [63, 35, 61, 37, 17], ⟨356, true, (25599/200000)⟩⟩, ⟨.polynomial 2, [52, 39, 50, 40, 5], ⟨234, true, (1207/12500)⟩⟩, ⟨.polynomial 2, [53, 40, 51, 41, 15], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 3, [43, 31, 42, 34, 5], ⟨347, true, (11843/100000)⟩⟩, ⟨.polynomial 4, [67, 35, 62, 40, 12], ⟨57, true, (1937/15625)⟩⟩, ⟨.polynomial 5, [42, 36, 41, 38, 13], ⟨157, true, (11843/100000)⟩⟩, ⟨.polynomial 6, [68, 31, 59, 43, 9], ⟨15, true, (1207/12500)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (1207/12500)⟩, ⟨157, true, (11843/100000)⟩, ⟨57, true, (1937/15625)⟩, ⟨347, true, (11843/100000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨234, true, (1207/12500)⟩, ⟨356, true, (25599/200000)⟩, ⟨579, false, (56841/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [69, 32, 60, 44, 22], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 7, [56, 43, 52, 47, 20], ⟨146, true, (64219/500000)⟩⟩, ⟨.polynomial 8, [49, 63, 42, 70, 46, 66, 16], ⟨56, true, (52809/500000)⟩⟩, ⟨.polynomial 9, [49, 62, 1, 70, 45, 66, 24], ⟨346, true, (52173/500000)⟩⟩, ⟨.polynomial 10, [51, 55, 44, 61, 50, 58, 17], ⟨246, true, (52809/500000)⟩⟩, ⟨.polynomial 11, [49, 54, 47, 57, 11, 55, 23], ⟨156, true, (104291/1000000)⟩⟩, ⟨.polynomial 12, [70, 10, 65, 52, 69, 48, 30], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 13, [61, 6, 56, 51, 59, 49, 26], ⟨569, true, (14397/125000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (14397/125000)⟩, ⟨468, true, (14397/125000)⟩, ⟨156, true, (104291/1000000)⟩, ⟨246, true, (52809/500000)⟩, ⟨346, true, (52173/500000)⟩, ⟨56, true, (52809/500000)⟩, ⟨146, true, (64219/500000)⟩, ⟨139, true, (100951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [78, 41, 70, 11, 74, 46, 20], ⟨47, true, (6703/62500)⟩⟩, ⟨.polynomial 15, [14, 3, 55, 63, 67, 48, 25], ⟨356, true, (14671/100000)⟩⟩, ⟨.polynomial 16, [57, 39, 54, 43, 56, 41, 19], ⟨379, true, (190739/1000000)⟩⟩, ⟨.polynomial 17, [79, 75, 7], ⟨34, true, (145173/500000)⟩⟩, ⟨.polynomial 18, [3, 14, 50], ⟨45, true, (40527/125000)⟩⟩, ⟨.polynomial 19, [77, 72, 6], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 20, [68, 63, 6], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 21, [18, 58, 53], ⟨345, true, (30443/100000)⟩⟩]
def state2 : List Endpoint := [⟨345, true, (30443/100000)⟩, ⟨259, true, (37647/125000)⟩, ⟨48, true, (37647/125000)⟩, ⟨45, true, (40527/125000)⟩, ⟨34, true, (145173/500000)⟩, ⟨379, true, (190739/1000000)⟩, ⟨356, true, (14671/100000)⟩, ⟨47, true, (6703/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [54, 51, 17], ⟨145, true, (30443/100000)⟩⟩, ⟨.polynomial 23, [2, 44], ⟨59, true, (24509/250000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (69557/100000)⟩⟩, ⟨.polynomial 25, [3], ⟨135, false, (69557/100000)⟩⟩, ⟨.polynomial 26, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 27, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 17, 86, 93, 4, 7, 58], ⟨569, true, (74903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [50, 77, 20, 94, 11, 28, 7], ⟨346, true, (18837/125000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (18837/125000)⟩, ⟨569, true, (74903/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (69557/100000)⟩, ⟨134, false, (69557/100000)⟩, ⟨59, true, (24509/250000)⟩, ⟨145, true, (30443/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [50, 0, 88, 92, 24, 68, 7], ⟨156, true, (39379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 15, 22, 93, 11, 70, 62], ⟨468, true, (25569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 68, 87, 94, 13, 10, 9], ⟨456, true, (153609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [48, 57, 86, 88, 100, 85, 83], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 70, 79, 0, 76, 17, 57], ⟨679, true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 70, 78, 1, 101, 98, 89], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [45, 68, 73, 33, 100, 17], ⟨57, true, (131443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 69, 74, 34, 3, 26, 85], ⟨267, true, (98883/1000000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (98883/1000000)⟩, ⟨57, true, (131443/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨679, true, (66491/500000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, true, (153609/500000)⟩, ⟨468, true, (25569/200000)⟩, ⟨156, true, (39379/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (98883/1000000)⟩, ⟨57, true, (131443/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨679, true, (66491/500000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, true, (153609/500000)⟩, ⟨468, true, (25569/200000)⟩, ⟨156, true, (39379/250000)⟩, ⟨569, true, (74903/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (69557/100000)⟩, ⟨134, false, (69557/100000)⟩, ⟨145, true, (30443/100000)⟩, ⟨345, true, (30443/100000)⟩, ⟨47, true, (6703/62500)⟩, ⟨139, true, (100951/1000000)⟩, ⟨347, true, (11843/100000)⟩, ⟨579, false, (56841/200000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 23, 31, 35, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 81, 83, 85, 86, 87, 88, 91, 92, 96, 99, 100, 102, 103, 104, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [23, 43, 46, 17, 47, 13], ⟨157, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [24, 44, 47, 18, 17, 40, 38], ⟨179, true, (47157/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [22, 1, 42, 45, 16, 51], ⟨347, true, (61317/500000)⟩⟩, ⟨.polynomial 28, [16, 13], ⟨158, true, (131723/500000)⟩⟩, ⟨.polynomial 29, [64, 6, 49], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 30, [20, 6, 48], ⟨45, true, (331691/1000000)⟩⟩, ⟨.polynomial 31, [64, 62, 12], ⟨48, true, (62769/200000)⟩⟩, ⟨.polynomial 32, [11, 58, 52], ⟨123, true, (75493/250000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (75493/250000)⟩, ⟨48, true, (62769/200000)⟩, ⟨45, true, (331691/1000000)⟩, ⟨13, true, (75493/250000)⟩, ⟨158, true, (131723/500000)⟩, ⟨347, true, (61317/500000)⟩, ⟨179, true, (47157/500000)⟩, ⟨157, true, (61317/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [61, 59, 15], ⟨125, true, (85879/250000)⟩⟩, ⟨.polynomial 34, [62, 59, 17], ⟨259, true, (167903/500000)⟩⟩, ⟨.polynomial 35, [10, 60, 13], ⟨279, true, (64973/200000)⟩⟩, ⟨.polynomial 36, [8, 57, 54], ⟨345, true, (154317/500000)⟩⟩, ⟨.polynomial 37, [55, 52, 11], ⟨145, true, (154317/500000)⟩⟩, ⟨.polynomial 2, [5, 61, 68, 62, 35], ⟨234, true, (12457/125000)⟩⟩, ⟨.polynomial 3, [2, 54, 63, 57, 34], ⟨347, true, (123329/1000000)⟩⟩, ⟨.polynomial 4, [76, 58, 9, 61, 38], ⟨57, true, (132679/1000000)⟩⟩]
def state6 : List Endpoint := [⟨57, true, (132679/1000000)⟩, ⟨347, true, (123329/1000000)⟩, ⟨234, true, (12457/125000)⟩, ⟨145, true, (154317/500000)⟩, ⟨345, true, (154317/500000)⟩, ⟨279, true, (64973/200000)⟩, ⟨259, true, (167903/500000)⟩, ⟨125, true, (85879/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [63, 59, 62, 3, 39], ⟨157, true, (123329/1000000)⟩⟩, ⟨.polynomial 38, [5, 54, 64, 58, 37], ⟨359, true, (267947/1000000)⟩⟩, ⟨.polynomial 6, [13, 55, 75, 65, 39], ⟨15, true, (12457/125000)⟩⟩, ⟨.polynomial 6, [14, 56, 76, 66, 48], ⟨139, true, (26047/250000)⟩⟩, ⟨.polynomial 39, [69, 57, 0, 7, 31], ⟨149, true, (104713/1000000)⟩⟩, ⟨.polynomial 40, [73, 59, 10, 64, 39], ⟨247, true, (136737/1000000)⟩⟩, ⟨.polynomial 8, [10, 24, 9, 82, 69, 80, 34], ⟨56, true, (151207/1000000)⟩⟩, ⟨.polynomial 10, [11, 74, 10, 27, 72, 76, 34], ⟨246, true, (151207/1000000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (151207/1000000)⟩, ⟨56, true, (151207/1000000)⟩, ⟨247, true, (136737/1000000)⟩, ⟨149, true, (104713/1000000)⟩, ⟨139, true, (26047/250000)⟩, ⟨15, true, (12457/125000)⟩, ⟨359, true, (267947/1000000)⟩, ⟨157, true, (123329/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [29, 4, 32, 73, 65, 69, 35], ⟨469, true, (22191/125000)⟩⟩, ⟨.polynomial 42, [86, 65, 6, 10, 20, 68, 36], ⟨47, true, (121007/1000000)⟩⟩, ⟨.polynomial 15, [12, 33, 75, 79, 18, 31, 50], ⟨356, true, (42541/250000)⟩⟩, ⟨.polynomial 43, [13, 10, 81, 73, 19, 70, 39], ⟨257, true, (30357/250000)⟩⟩, ⟨.polynomial 16, [16, 26, 75, 66, 77, 64, 48], ⟨379, true, (196359/1000000)⟩⟩, ⟨.polynomial 44, [7, 1, 72], ⟨245, true, (70233/200000)⟩⟩, ⟨.polynomial 45, [6, 80, 5], ⟨249, true, (84347/200000)⟩⟩, ⟨.polynomial 21, [16, 77, 74], ⟨345, true, (309329/1000000)⟩⟩]
def state8 : List Endpoint := [⟨345, true, (309329/1000000)⟩, ⟨249, true, (84347/200000)⟩, ⟨245, true, (70233/200000)⟩, ⟨379, true, (196359/1000000)⟩, ⟨257, true, (30357/250000)⟩, ⟨356, true, (42541/250000)⟩, ⟨47, true, (121007/1000000)⟩, ⟨469, true, (22191/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [43, 14, 41], ⟨139, false, (676623/1000000)⟩⟩, ⟨.polynomial 22, [76, 73, 16], ⟨145, true, (309329/1000000)⟩⟩, ⟨.polynomial 47, [44], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 48, [45], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 23, [26, 69], ⟨59, true, (109309/1000000)⟩⟩, ⟨.polynomial 24, [3], ⟨134, false, (690671/1000000)⟩⟩, ⟨.polynomial 25, [6], ⟨135, false, (690671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [73, 15, 97, 101, 20, 30, 5], ⟨156, true, (10049/62500)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (10049/62500)⟩, ⟨135, false, (690671/1000000)⟩, ⟨134, false, (690671/1000000)⟩, ⟨59, true, (109309/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨145, true, (309329/1000000)⟩, ⟨139, false, (676623/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨156, true, (10049/62500)⟩, ⟨135, false, (690671/1000000)⟩, ⟨134, false, (690671/1000000)⟩, ⟨59, true, (109309/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨145, true, (309329/1000000)⟩, ⟨139, false, (676623/1000000)⟩, ⟨345, true, (309329/1000000)⟩, ⟨249, true, (84347/200000)⟩, ⟨245, true, (70233/200000)⟩, ⟨379, true, (196359/1000000)⟩, ⟨257, true, (30357/250000)⟩, ⟨356, true, (42541/250000)⟩, ⟨47, true, (121007/1000000)⟩, ⟨246, true, (151207/1000000)⟩, ⟨56, true, (151207/1000000)⟩, ⟨247, true, (136737/1000000)⟩, ⟨149, true, (104713/1000000)⟩, ⟨57, true, (132679/1000000)⟩, ⟨347, true, (123329/1000000)⟩, ⟨234, true, (12457/125000)⟩, ⟨279, true, (64973/200000)⟩, ⟨259, true, (167903/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (62769/200000)⟩, ⟨13, true, (75493/250000)⟩, ⟨158, true, (131723/500000)⟩, ⟨16, true, (28993/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 24, 25, 26, 29, 30, 32, 33, 35, 36, 42, 49, 50, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [45, 15, 66, 69, 3, 23, 50], ⟨569, true, (40677/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 14, 17, 69, 26, 58, 52], ⟨468, true, (1087/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [44, 56, 30, 70, 7, 6, 29], ⟨568, true, (250509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [44, 55, 22, 17, 68, 21, 50], ⟨179, true, (23813/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 50, 68, 32, 75, 28, 67], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 59, 65, 0, 15, 13, 11], ⟨456, true, (39403/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 60, 66, 1, 28, 17, 2], ⟨679, true, (70927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 60, 66, 2, 77, 33, 72], ⟨16, true, (118809/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨679, true, (70927/500000)⟩, ⟨456, true, (39403/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (23813/250000)⟩, ⟨568, true, (250509/1000000)⟩, ⟨468, true, (1087/8000)⟩, ⟨569, true, (40677/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [44, 60, 20, 25, 31, 58], ⟨579, true, (94359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [43, 61, 64, 29, 30, 45], ⟨247, false, (2227/5000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 62, 65, 30, 5, 25, 71], ⟨267, true, (13361/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [45, 63, 66, 31, 67, 17], ⟨157, true, (123443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [44, 0, 61, 64, 20, 70], ⟨347, true, (123443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [44, 4, 61, 65, 23, 22], ⟨247, true, (38217/250000)⟩⟩, ⟨.polynomial 28, [20, 44], ⟨158, true, (53537/200000)⟩⟩, ⟨.polynomial 29, [83, 7, 69], ⟨13, true, (304809/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (304809/1000000)⟩, ⟨158, true, (53537/200000)⟩, ⟨247, true, (38217/250000)⟩, ⟨347, true, (123443/1000000)⟩, ⟨157, true, (123443/1000000)⟩, ⟨267, true, (13361/125000)⟩, ⟨247, false, (2227/5000)⟩, ⟨579, true, (94359/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [82, 80, 14], ⟨48, true, (103/320)⟩⟩, ⟨.polynomial 32, [12, 77, 71], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 49, [4, 30, 70], ⟨245, true, (5739/15625)⟩⟩, ⟨.polynomial 33, [80, 79, 19], ⟨125, true, (10837/31250)⟩⟩, ⟨.polynomial 34, [81, 79, 19], ⟨259, true, (87177/250000)⟩⟩, ⟨.polynomial 35, [10, 80, 14], ⟨279, true, (170871/500000)⟩⟩, ⟨.polynomial 36, [9, 77, 74], ⟨345, true, (309443/1000000)⟩⟩, ⟨.polynomial 37, [75, 72, 11], ⟨145, true, (309443/1000000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (309443/1000000)⟩, ⟨345, true, (309443/1000000)⟩, ⟨279, true, (170871/500000)⟩, ⟨259, true, (87177/250000)⟩, ⟨125, true, (10837/31250)⟩, ⟨245, true, (5739/15625)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (103/320)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [76, 72, 15], ⟨459, true, (280359/1000000)⟩⟩, ⟨.polynomial 2, [7, 82, 88, 83, 58], ⟨234, true, (100039/1000000)⟩⟩, ⟨.polynomial 50, [7, 74, 35, 78, 57], ⟨247, true, (156059/1000000)⟩⟩, ⟨.polynomial 3, [4, 76, 85, 79, 59], ⟨347, true, (61731/500000)⟩⟩, ⟨.polynomial 5, [84, 80, 83, 4, 62], ⟨157, true, (61731/500000)⟩⟩, ⟨.polynomial 38, [6, 76, 85, 4, 61], ⟨359, true, (269137/1000000)⟩⟩, ⟨.polynomial 6, [14, 77, 95, 86, 37], ⟨15, true, (102017/1000000)⟩⟩, ⟨.polynomial 6, [15, 78, 96, 87, 71], ⟨139, true, (26147/250000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (26147/250000)⟩, ⟨15, true, (102017/1000000)⟩, ⟨359, true, (269137/1000000)⟩, ⟨157, true, (61731/500000)⟩, ⟨347, true, (61731/500000)⟩, ⟨247, true, (156059/1000000)⟩, ⟨234, true, (100039/1000000)⟩, ⟨459, true, (280359/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨139, true, (26147/250000)⟩, ⟨15, true, (102017/1000000)⟩, ⟨359, true, (269137/1000000)⟩, ⟨157, true, (61731/500000)⟩, ⟨347, true, (61731/500000)⟩, ⟨247, true, (156059/1000000)⟩, ⟨234, true, (100039/1000000)⟩, ⟨459, true, (280359/1000000)⟩, ⟨145, true, (309443/1000000)⟩, ⟨345, true, (309443/1000000)⟩, ⟨279, true, (170871/500000)⟩, ⟨259, true, (87177/250000)⟩, ⟨125, true, (10837/31250)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (103/320)⟩, ⟨13, true, (304809/1000000)⟩, ⟨158, true, (53537/200000)⟩, ⟨247, false, (2227/5000)⟩, ⟨16, true, (118809/1000000)⟩, ⟨456, true, (39403/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨568, true, (250509/1000000)⟩, ⟨569, true, (40677/250000)⟩, ⟨156, true, (10049/62500)⟩, ⟨135, false, (690671/1000000)⟩, ⟨134, false, (690671/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨257, true, (30357/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 22, 24, 26, 27, 29, 31, 32, 33, 34, 36, 37, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [28, 47, 10, 50, 17], ⟨579, true, (9671/100000)⟩⟩, ⟨.polynomial 8, [10, 19, 9, 67, 55, 65, 26], ⟨56, true, (38449/250000)⟩⟩, ⟨.polynomial 10, [11, 60, 10, 22, 58, 61, 26], ⟨246, true, (38449/250000)⟩⟩, ⟨.polynomial 41, [22, 3, 25, 59, 10, 55, 27], ⟨469, true, (188531/1000000)⟩⟩, ⟨.polynomial 15, [10, 27, 60, 63, 17, 23, 39], ⟨356, true, (34877/200000)⟩⟩, ⟨.polynomial 43, [11, 8, 65, 58, 18, 55, 30], ⟨257, true, (122759/1000000)⟩⟩, ⟨.polynomial 51, [32, 24, 33, 58, 71, 29, 49], ⟨168, true, (96691/1000000)⟩⟩, ⟨.polynomial 52, [5, 69, 28], ⟨58, true, (99461/200000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (99461/200000)⟩, ⟨168, true, (96691/1000000)⟩, ⟨257, true, (122759/1000000)⟩, ⟨356, true, (34877/200000)⟩, ⟨469, true, (188531/1000000)⟩, ⟨246, true, (38449/250000)⟩, ⟨56, true, (38449/250000)⟩, ⟨579, true, (9671/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [13, 2, 58], ⟨245, true, (185909/500000)⟩⟩, ⟨.polynomial 45, [6, 66, 5], ⟨249, true, (435327/1000000)⟩⟩, ⟨.polynomial 21, [14, 63, 60], ⟨345, true, (154731/500000)⟩⟩, ⟨.polynomial 46, [35, 13, 40], ⟨139, false, (335267/500000)⟩⟩, ⟨.polynomial 22, [62, 60, 15], ⟨145, true, (154731/500000)⟩⟩, ⟨.polynomial 53, [63, 60, 12], ⟨459, true, (28271/100000)⟩⟩, ⟨.polynomial 23, [25, 58], ⟨59, true, (113509/1000000)⟩⟩, ⟨.polynomial 24, [2], ⟨134, false, (345269/500000)⟩⟩]
def state15 : List Endpoint := [⟨134, false, (345269/500000)⟩, ⟨59, true, (113509/1000000)⟩, ⟨459, true, (28271/100000)⟩, ⟨145, true, (154731/500000)⟩, ⟨139, false, (335267/500000)⟩, ⟨345, true, (154731/500000)⟩, ⟨249, true, (435327/1000000)⟩, ⟨245, true, (185909/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [5], ⟨135, false, (345269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 14, 81, 84, 18, 29, 4], ⟨156, true, (162967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [63, 15, 82, 85, 3, 29, 4], ⟨569, true, (33603/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 14, 17, 85, 33, 74, 68], ⟨468, true, (17317/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 72, 38, 86, 12, 46, 36], ⟨568, true, (251431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 14, 83, 39, 90, 34, 82], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 74, 80, 0, 13, 11, 9], ⟨456, true, (39781/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 74, 80, 1, 91, 38, 86], ⟨16, true, (2979/25000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (2979/25000)⟩, ⟨456, true, (39781/125000)⟩, ⟨236, true, (2979/25000)⟩, ⟨568, true, (251431/1000000)⟩, ⟨468, true, (17317/125000)⟩, ⟨569, true, (33603/200000)⟩, ⟨156, true, (162967/1000000)⟩, ⟨135, false, (345269/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨16, true, (2979/25000)⟩, ⟨456, true, (39781/125000)⟩, ⟨236, true, (2979/25000)⟩, ⟨568, true, (251431/1000000)⟩, ⟨468, true, (17317/125000)⟩, ⟨569, true, (33603/200000)⟩, ⟨156, true, (162967/1000000)⟩, ⟨135, false, (345269/500000)⟩, ⟨134, false, (345269/500000)⟩, ⟨459, true, (28271/100000)⟩, ⟨145, true, (154731/500000)⟩, ⟨139, false, (335267/500000)⟩, ⟨345, true, (154731/500000)⟩, ⟨249, true, (435327/1000000)⟩, ⟨245, true, (185909/500000)⟩, ⟨257, true, (122759/1000000)⟩, ⟨56, true, (38449/250000)⟩, ⟨347, true, (61731/500000)⟩, ⟨247, true, (156059/1000000)⟩, ⟨259, true, (87177/250000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 22, 28, 29, 35, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [28, 42, 15, 18, 19, 9], ⟨579, true, (97297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [27, 43, 46, 18, 47, 11], ⟨157, true, (24693/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [26, 0, 42, 44, 14, 50], ⟨347, true, (24693/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [26, 2, 42, 45, 17, 16], ⟨247, true, (79821/500000)⟩⟩, ⟨.polynomial 28, [14, 26], ⟨158, true, (267801/1000000)⟩⟩, ⟨.polynomial 29, [63, 5, 49], ⟨13, true, (7629/25000)⟩⟩, ⟨.polynomial 31, [62, 60, 10], ⟨48, true, (40567/125000)⟩⟩, ⟨.polynomial 54, [23, 61, 10], ⟨58, true, (498227/1000000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (498227/1000000)⟩, ⟨48, true, (40567/125000)⟩, ⟨13, true, (7629/25000)⟩, ⟨158, true, (267801/1000000)⟩, ⟨247, true, (79821/500000)⟩, ⟨347, true, (24693/200000)⟩, ⟨157, true, (24693/200000)⟩, ⟨579, true, (97297/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [10, 58, 52], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 49, [5, 24, 51], ⟨245, true, (375401/1000000)⟩⟩, ⟨.polynomial 33, [61, 60, 16], ⟨125, true, (348967/1000000)⟩⟩, ⟨.polynomial 34, [62, 60, 16], ⟨259, true, (70803/200000)⟩⟩, ⟨.polynomial 36, [9, 57, 54], ⟨345, true, (61893/200000)⟩⟩, ⟨.polynomial 37, [55, 53, 11], ⟨145, true, (61893/200000)⟩⟩, ⟨.polynomial 0, [56, 53, 13], ⟨459, true, (283297/1000000)⟩⟩, ⟨.polynomial 2, [6, 62, 68, 63, 40], ⟨234, true, (50043/500000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (50043/500000)⟩, ⟨459, true, (283297/1000000)⟩, ⟨145, true, (61893/200000)⟩, ⟨345, true, (61893/200000)⟩, ⟨259, true, (70803/200000)⟩, ⟨125, true, (348967/1000000)⟩, ⟨245, true, (375401/1000000)⟩, ⟨123, true, (7629/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [6, 55, 29, 58, 39], ⟨247, true, (3207/20000)⟩⟩, ⟨.polynomial 3, [4, 57, 65, 59, 41], ⟨347, true, (61733/500000)⟩⟩, ⟨.polynomial 55, [33, 3, 6, 60, 46], ⟨579, true, (24529/250000)⟩⟩, ⟨.polynomial 5, [65, 61, 64, 5, 45], ⟨157, true, (61733/500000)⟩⟩, ⟨.polynomial 38, [7, 58, 66, 5, 44], ⟨359, true, (10857/40000)⟩⟩, ⟨.polynomial 6, [15, 59, 76, 67, 32], ⟨15, true, (6437/62500)⟩⟩, ⟨.polynomial 6, [16, 60, 77, 68, 54], ⟨139, true, (104637/1000000)⟩⟩, ⟨.polynomial 8, [10, 23, 9, 81, 69, 79, 31], ⟨56, true, (153989/1000000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (153989/1000000)⟩, ⟨139, true, (104637/1000000)⟩, ⟨15, true, (6437/62500)⟩, ⟨359, true, (10857/40000)⟩, ⟨157, true, (61733/500000)⟩, ⟨579, true, (24529/250000)⟩, ⟨347, true, (61733/500000)⟩, ⟨247, true, (3207/20000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [11, 74, 10, 26, 72, 75, 31], ⟨246, true, (153989/1000000)⟩⟩, ⟨.polynomial 41, [26, 2, 30, 73, 10, 69, 32], ⟨469, true, (38561/200000)⟩⟩, ⟨.polynomial 15, [10, 32, 74, 77, 17, 27, 53], ⟨356, true, (87911/500000)⟩⟩, ⟨.polynomial 43, [11, 7, 79, 72, 18, 69, 35], ⟨257, true, (122839/1000000)⟩⟩, ⟨.polynomial 51, [48, 28, 20, 72, 85, 34, 63], ⟨168, true, (19469/200000)⟩⟩, ⟨.polynomial 52, [5, 83, 32], ⟨58, true, (24921/50000)⟩⟩, ⟨.polynomial 44, [13, 2, 72], ⟨245, true, (376189/1000000)⟩⟩, ⟨.polynomial 45, [6, 80, 5], ⟨249, true, (219897/500000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (219897/500000)⟩, ⟨245, true, (376189/1000000)⟩, ⟨58, true, (24921/50000)⟩, ⟨168, true, (19469/200000)⟩, ⟨257, true, (122839/1000000)⟩, ⟨356, true, (87911/500000)⟩, ⟨469, true, (38561/200000)⟩, ⟨246, true, (153989/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [14, 77, 74], ⟨345, true, (154733/500000)⟩⟩, ⟨.polynomial 46, [40, 12, 54], ⟨139, false, (668113/1000000)⟩⟩, ⟨.polynomial 22, [76, 74, 14], ⟨145, true, (154733/500000)⟩⟩, ⟨.polynomial 53, [77, 74, 16], ⟨459, true, (71029/250000)⟩⟩, ⟨.polynomial 23, [24, 72], ⟨59, true, (28809/250000)⟩⟩, ⟨.polynomial 24, [2], ⟨134, false, (345267/500000)⟩⟩, ⟨.polynomial 25, [5], ⟨135, false, (345267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [76, 14, 95, 98, 17, 28, 4], ⟨156, true, (81987/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (81987/500000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨59, true, (28809/250000)⟩, ⟨459, true, (71029/250000)⟩, ⟨145, true, (154733/500000)⟩, ⟨139, false, (668113/1000000)⟩, ⟨345, true, (154733/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨156, true, (81987/500000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨59, true, (28809/250000)⟩, ⟨459, true, (71029/250000)⟩, ⟨145, true, (154733/500000)⟩, ⟨139, false, (668113/1000000)⟩, ⟨345, true, (154733/500000)⟩, ⟨249, true, (219897/500000)⟩, ⟨245, true, (376189/1000000)⟩, ⟨58, true, (24921/50000)⟩, ⟨168, true, (19469/200000)⟩, ⟨257, true, (122839/1000000)⟩, ⟨356, true, (87911/500000)⟩, ⟨246, true, (153989/1000000)⟩, ⟨56, true, (153989/1000000)⟩, ⟨157, true, (61733/500000)⟩, ⟨247, true, (3207/20000)⟩, ⟨259, true, (70803/200000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (40567/125000)⟩, ⟨13, true, (7629/25000)⟩, ⟨158, true, (267801/1000000)⟩, ⟨16, true, (2979/25000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 23, 28, 31, 33, 34, 35, 40, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [40, 14, 58, 61, 3, 18, 4], ⟨569, true, (170181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [39, 14, 16, 61, 21, 50, 44], ⟨468, true, (27889/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [39, 48, 25, 62, 12, 26, 24], ⟨568, true, (62901/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 14, 59, 26, 66, 22, 58], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [37, 50, 56, 0, 13, 11, 9], ⟨456, true, (79717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [37, 50, 56, 1, 67, 26, 62], ⟨16, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [37, 50, 18, 23, 24, 10], ⟨579, true, (19659/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [34, 0, 49, 51, 16, 15], ⟨247, true, (16139/100000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (16139/100000)⟩, ⟨579, true, (19659/200000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨456, true, (79717/250000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨568, true, (62901/250000)⟩, ⟨468, true, (27889/200000)⟩, ⟨569, true, (170181/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [13, 34], ⟨158, true, (66951/250000)⟩⟩, ⟨.polynomial 29, [69, 3, 55], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 31, [68, 66, 8], ⟨48, true, (65089/200000)⟩⟩, ⟨.polynomial 54, [26, 67, 8], ⟨58, true, (498593/1000000)⟩⟩, ⟨.polynomial 32, [8, 64, 58], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 49, [5, 25, 57], ⟨245, true, (377229/1000000)⟩⟩, ⟨.polynomial 33, [67, 66, 14], ⟨125, true, (174987/500000)⟩⟩, ⟨.polynomial 34, [68, 66, 14], ⟨259, true, (356181/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (356181/1000000)⟩, ⟨125, true, (174987/500000)⟩, ⟨245, true, (377229/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨58, true, (498593/1000000)⟩, ⟨48, true, (65089/200000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨158, true, (66951/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [60, 58, 9], ⟨459, true, (56859/200000)⟩⟩, ⟨.polynomial 2, [4, 66, 72, 67, 46], ⟨234, true, (25023/250000)⟩⟩, ⟨.polynomial 50, [4, 60, 26, 62, 45], ⟨247, true, (32319/200000)⟩⟩, ⟨.polynomial 55, [31, 2, 3, 63, 50], ⟨579, true, (98619/1000000)⟩⟩, ⟨.polynomial 38, [27, 61, 68, 3, 48], ⟨359, true, (272201/1000000)⟩⟩, ⟨.polynomial 6, [11, 62, 78, 69, 27], ⟨15, true, (103371/1000000)⟩⟩, ⟨.polynomial 6, [12, 63, 79, 70, 57], ⟨139, true, (104643/1000000)⟩⟩, ⟨.polynomial 8, [30, 17, 28, 83, 71, 81, 25], ⟨56, true, (15401/100000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (15401/100000)⟩, ⟨139, true, (104643/1000000)⟩, ⟨15, true, (103371/1000000)⟩, ⟨359, true, (272201/1000000)⟩, ⟨579, true, (98619/1000000)⟩, ⟨247, true, (32319/200000)⟩, ⟨234, true, (25023/250000)⟩, ⟨459, true, (56859/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [31, 76, 29, 20, 74, 77, 25], ⟨246, true, (15401/100000)⟩⟩, ⟨.polynomial 41, [20, 2, 24, 75, 8, 71, 26], ⟨469, true, (19441/100000)⟩⟩, ⟨.polynomial 15, [8, 26, 76, 79, 13, 21, 56], ⟨356, true, (176169/1000000)⟩⟩, ⟨.polynomial 43, [9, 43, 81, 74, 14, 71, 29], ⟨257, true, (122847/1000000)⟩⟩, ⟨.polynomial 51, [52, 22, 16, 74, 87, 28, 66], ⟨168, true, (97501/1000000)⟩⟩, ⟨.polynomial 52, [5, 85, 26], ⟨58, true, (249307/500000)⟩⟩, ⟨.polynomial 44, [11, 2, 74], ⟨245, true, (188721/500000)⟩⟩, ⟨.polynomial 45, [6, 82, 5], ⟨249, true, (22071/50000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (22071/50000)⟩, ⟨245, true, (188721/500000)⟩, ⟨58, true, (249307/500000)⟩, ⟨168, true, (97501/1000000)⟩, ⟨257, true, (122847/1000000)⟩, ⟨356, true, (176169/1000000)⟩, ⟨469, true, (19441/100000)⟩, ⟨246, true, (15401/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨249, true, (22071/50000)⟩, ⟨245, true, (188721/500000)⟩, ⟨58, true, (249307/500000)⟩, ⟨168, true, (97501/1000000)⟩, ⟨257, true, (122847/1000000)⟩, ⟨356, true, (176169/1000000)⟩, ⟨246, true, (15401/100000)⟩, ⟨56, true, (15401/100000)⟩, ⟨15, true, (103371/1000000)⟩, ⟨359, true, (272201/1000000)⟩, ⟨579, true, (98619/1000000)⟩, ⟨247, true, (32319/200000)⟩, ⟨259, true, (356181/1000000)⟩, ⟨125, true, (174987/500000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (65089/200000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨158, true, (66951/250000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨145, true, (154733/500000)⟩, ⟨345, true, (154733/500000)⟩, ⟨157, true, (61733/500000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 16, 17, 19, 21, 22, 23, 26, 33, 34, 37, 39, 48, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [19, 9, 25], ⟨139, false, (667333/1000000)⟩⟩, ⟨.polynomial 53, [44, 42, 11], ⟨459, true, (284619/1000000)⟩⟩, ⟨.polynomial 23, [14, 40], ⟨59, true, (115941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [42, 9, 60, 63, 11, 16, 24], ⟨156, true, (82193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [43, 10, 61, 64, 1, 16, 2], ⟨569, true, (10691/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [42, 10, 12, 64, 20, 53, 47], ⟨468, true, (139719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [42, 51, 24, 65, 8, 30, 23], ⟨568, true, (15727/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 10, 62, 25, 69, 21, 61], ⟨236, true, (14901/125000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨568, true, (15727/62500)⟩, ⟨468, true, (139719/1000000)⟩, ⟨569, true, (10691/62500)⟩, ⟨156, true, (82193/500000)⟩, ⟨59, true, (115941/1000000)⟩, ⟨459, true, (284619/1000000)⟩, ⟨139, false, (667333/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [40, 53, 59, 0, 9, 30, 29], ⟨456, true, (79761/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [40, 53, 59, 1, 70, 25, 65], ⟨16, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [40, 53, 14, 21, 22, 8], ⟨579, true, (2467/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [37, 0, 52, 54, 12, 11], ⟨247, true, (161959/1000000)⟩⟩, ⟨.polynomial 29, [71, 2, 57], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 31, [70, 68, 7], ⟨48, true, (325719/1000000)⟩⟩, ⟨.polynomial 54, [21, 69, 7], ⟨58, true, (249321/500000)⟩⟩, ⟨.polynomial 32, [7, 66, 60], ⟨123, true, (38151/125000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (38151/125000)⟩, ⟨58, true, (249321/500000)⟩, ⟨48, true, (325719/1000000)⟩, ⟨13, true, (38151/125000)⟩, ⟨247, true, (161959/1000000)⟩, ⟨579, true, (2467/25000)⟩, ⟨16, true, (14901/125000)⟩, ⟨456, true, (79761/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [4, 20, 59], ⟨245, true, (188903/500000)⟩⟩, ⟨.polynomial 33, [69, 68, 13], ⟨125, true, (175193/500000)⟩⟩, ⟨.polynomial 34, [70, 68, 13], ⟨259, true, (5579/15625)⟩⟩, ⟨.polynomial 0, [62, 60, 8], ⟨459, true, (7117/25000)⟩⟩, ⟨.polynomial 2, [4, 68, 74, 69, 48], ⟨234, true, (100093/1000000)⟩⟩, ⟨.polynomial 50, [4, 62, 21, 64, 47], ⟨247, true, (162031/1000000)⟩⟩, ⟨.polynomial 55, [26, 2, 3, 65, 52], ⟨579, true, (98809/1000000)⟩⟩, ⟨.polynomial 38, [45, 63, 70, 3, 50], ⟨359, true, (272501/1000000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (272501/1000000)⟩, ⟨579, true, (98809/1000000)⟩, ⟨247, true, (162031/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨459, true, (7117/25000)⟩, ⟨259, true, (5579/15625)⟩, ⟨125, true, (175193/500000)⟩, ⟨245, true, (188903/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [11, 64, 80, 71, 23], ⟨15, true, (25873/250000)⟩⟩, ⟨.polynomial 6, [12, 65, 81, 72, 59], ⟨139, true, (26161/250000)⟩⟩, ⟨.polynomial 8, [48, 16, 47, 85, 73, 83, 46], ⟨56, true, (38503/250000)⟩⟩, ⟨.polynomial 10, [49, 78, 48, 19, 76, 79, 46], ⟨246, true, (38503/250000)⟩⟩, ⟨.polynomial 41, [19, 2, 23, 77, 8, 73, 47], ⟨469, true, (195043/1000000)⟩⟩, ⟨.polynomial 15, [8, 25, 78, 81, 13, 20, 58], ⟨356, true, (4407/25000)⟩⟩, ⟨.polynomial 43, [9, 53, 83, 76, 14, 73, 50], ⟨257, true, (3839/31250)⟩⟩, ⟨.polynomial 51, [55, 21, 16, 76, 89, 27, 68], ⟨168, true, (97551/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (97551/1000000)⟩, ⟨257, true, (3839/31250)⟩, ⟨356, true, (4407/25000)⟩, ⟨469, true, (195043/1000000)⟩, ⟨246, true, (38503/250000)⟩, ⟨56, true, (38503/250000)⟩, ⟨139, true, (26161/250000)⟩, ⟨15, true, (25873/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨168, true, (97551/1000000)⟩, ⟨257, true, (3839/31250)⟩, ⟨356, true, (4407/25000)⟩, ⟨469, true, (195043/1000000)⟩, ⟨246, true, (38503/250000)⟩, ⟨56, true, (38503/250000)⟩, ⟨139, true, (26161/250000)⟩, ⟨15, true, (25873/250000)⟩, ⟨359, true, (272501/1000000)⟩, ⟨579, true, (98809/1000000)⟩, ⟨247, true, (162031/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨259, true, (5579/15625)⟩, ⟨125, true, (175193/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (325719/1000000)⟩, ⟨13, true, (38151/125000)⟩, ⟨16, true, (14901/125000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨145, true, (154733/500000)⟩, ⟨345, true, (154733/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 22, 51, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [10, 1, 37], ⟨245, true, (377879/1000000)⟩⟩, ⟨.polynomial 45, [5, 45, 4], ⟨249, true, (88411/200000)⟩⟩, ⟨.polynomial 46, [20, 10, 24], ⟨139, false, (667033/1000000)⟩⟩, ⟨.polynomial 53, [40, 38, 12], ⟨459, true, (284809/1000000)⟩⟩, ⟨.polynomial 23, [16, 36], ⟨59, true, (58113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [38, 9, 55, 57, 12, 18, 25], ⟨156, true, (16453/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [39, 10, 56, 58, 1, 18, 2], ⟨569, true, (171407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 9, 12, 58, 22, 49, 43], ⟨468, true, (34951/250000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (34951/250000)⟩, ⟨569, true, (171407/1000000)⟩, ⟨156, true, (16453/100000)⟩, ⟨59, true, (58113/500000)⟩, ⟨459, true, (284809/1000000)⟩, ⟨139, false, (667033/1000000)⟩, ⟨249, true, (88411/200000)⟩, ⟨245, true, (377879/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 8, 56, 25, 62, 22, 55], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [37, 48, 54, 0, 8, 30, 29], ⟨456, true, (159553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [37, 48, 54, 1, 63, 26, 59], ⟨16, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [37, 48, 12, 21, 23, 7], ⟨579, true, (6177/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [35, 0, 47, 49, 11, 10], ⟨247, true, (162171/1000000)⟩⟩, ⟨.polynomial 29, [64, 2, 52], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 31, [64, 62, 6], ⟨48, true, (81451/250000)⟩⟩, ⟨.polynomial 32, [6, 60, 54], ⟨123, true, (305209/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (305209/1000000)⟩, ⟨48, true, (81451/250000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨247, true, (162171/1000000)⟩, ⟨579, true, (6177/62500)⟩, ⟨16, true, (119209/1000000)⟩, ⟨456, true, (159553/500000)⟩, ⟨236, true, (119209/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [3, 17, 53], ⟨245, true, (378019/1000000)⟩⟩, ⟨.polynomial 33, [63, 62, 11], ⟨125, true, (35053/100000)⟩⟩, ⟨.polynomial 34, [64, 62, 11], ⟨259, true, (357407/1000000)⟩⟩, ⟨.polynomial 0, [56, 54, 7], ⟨459, true, (8901/31250)⟩⟩, ⟨.polynomial 50, [3, 55, 18, 57, 43], ⟨247, true, (162199/1000000)⟩⟩, ⟨.polynomial 55, [22, 1, 2, 58, 47], ⟨579, true, (98883/1000000)⟩⟩, ⟨.polynomial 38, [43, 56, 63, 2, 46], ⟨359, true, (272619/1000000)⟩⟩, ⟨.polynomial 6, [9, 57, 72, 64, 20], ⟨15, true, (103539/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (103539/1000000)⟩, ⟨359, true, (272619/1000000)⟩, ⟨579, true, (98883/1000000)⟩, ⟨247, true, (162199/1000000)⟩, ⟨459, true, (8901/31250)⟩, ⟨259, true, (357407/1000000)⟩, ⟨125, true, (35053/100000)⟩, ⟨245, true, (378019/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [45, 13, 44, 75, 65, 74, 43], ⟨56, true, (154013/1000000)⟩⟩, ⟨.polynomial 10, [46, 70, 45, 16, 68, 71, 43], ⟨246, true, (154013/1000000)⟩⟩, ⟨.polynomial 41, [16, 32, 19, 69, 6, 65, 44], ⟨469, true, (39059/200000)⟩⟩, ⟨.polynomial 15, [38, 21, 70, 73, 11, 17, 52], ⟨356, true, (88159/500000)⟩⟩, ⟨.polynomial 44, [7, 29, 65], ⟨245, true, (378047/1000000)⟩⟩, ⟨.polynomial 45, [3, 73, 2], ⟨249, true, (110577/250000)⟩⟩, ⟨.polynomial 46, [48, 7, 52], ⟨139, false, (133383/200000)⟩⟩, ⟨.polynomial 53, [68, 66, 9], ⟨459, true, (284883/1000000)⟩⟩]
def state33 : List Endpoint := [⟨459, true, (284883/1000000)⟩, ⟨139, false, (133383/200000)⟩, ⟨249, true, (110577/250000)⟩, ⟨245, true, (378047/1000000)⟩, ⟨356, true, (88159/500000)⟩, ⟨469, true, (39059/200000)⟩, ⟨246, true, (154013/1000000)⟩, ⟨56, true, (154013/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨459, true, (284883/1000000)⟩, ⟨139, false, (133383/200000)⟩, ⟨249, true, (110577/250000)⟩, ⟨245, true, (378047/1000000)⟩, ⟨356, true, (88159/500000)⟩, ⟨246, true, (154013/1000000)⟩, ⟨56, true, (154013/1000000)⟩, ⟨15, true, (103539/1000000)⟩, ⟨247, true, (162199/1000000)⟩, ⟨259, true, (357407/1000000)⟩, ⟨125, true, (35053/100000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (81451/250000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨257, true, (3839/31250)⟩, ⟨139, true, (26161/250000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨145, true, (154733/500000)⟩, ⟨345, true, (154733/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 14, 16, 17, 18, 21, 23, 33, 38, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [9, 31], ⟨59, true, (5817/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [33, 6, 49, 51, 8, 11, 22], ⟨156, true, (20573/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [34, 7, 50, 52, 1, 11, 2], ⟨569, true, (42887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [33, 7, 9, 52, 15, 43, 38], ⟨468, true, (139831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [32, 41, 47, 19, 7, 26, 25], ⟨456, true, (319129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [32, 41, 21, 13, 14, 5], ⟨579, true, (24723/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [30, 0, 40, 42, 9, 8], ⟨247, true, (81127/500000)⟩⟩, ⟨.polynomial 31, [55, 53, 3], ⟨48, true, (325831/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (325831/1000000)⟩, ⟨247, true, (81127/500000)⟩, ⟨579, true, (24723/250000)⟩, ⟨456, true, (319129/1000000)⟩, ⟨468, true, (139831/1000000)⟩, ⟨569, true, (42887/250000)⟩, ⟨156, true, (20573/125000)⟩, ⟨59, true, (5817/50000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [1, 24, 44], ⟨245, true, (189051/500000)⟩⟩, ⟨.polynomial 33, [53, 52, 7], ⟨125, true, (43823/125000)⟩⟩, ⟨.polynomial 34, [54, 52, 7], ⟨259, true, (89387/250000)⟩⟩, ⟨.polynomial 0, [47, 45, 5], ⟨459, true, (71223/250000)⟩⟩, ⟨.polynomial 50, [3, 46, 14, 48, 36], ⟨247, true, (32453/200000)⟩⟩, ⟨.polynomial 55, [29, 1, 2, 49, 40], ⟨579, true, (98913/1000000)⟩⟩, ⟨.polynomial 38, [36, 47, 53, 2, 39], ⟨359, true, (54533/200000)⟩⟩, ⟨.polynomial 6, [28, 48, 62, 54, 16], ⟨15, true, (103557/1000000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (103557/1000000)⟩, ⟨359, true, (54533/200000)⟩, ⟨579, true, (98913/1000000)⟩, ⟨247, true, (32453/200000)⟩, ⟨459, true, (71223/250000)⟩, ⟨259, true, (89387/250000)⟩, ⟨125, true, (43823/125000)⟩, ⟨245, true, (189051/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [11, 33, 13, 57, 4, 53, 35], ⟨469, true, (48849/250000)⟩⟩, ⟨.polynomial 15, [35, 15, 58, 61, 28, 12, 43], ⟨356, true, (44083/250000)⟩⟩, ⟨.polynomial 44, [5, 34, 54], ⟨245, true, (378113/1000000)⟩⟩, ⟨.polynomial 45, [24, 61, 2], ⟨249, true, (442409/1000000)⟩⟩, ⟨.polynomial 46, [39, 5, 43], ⟨139, false, (666869/1000000)⟩⟩, ⟨.polynomial 53, [57, 55, 7], ⟨459, true, (284913/1000000)⟩⟩, ⟨.polynomial 23, [11, 53], ⟨59, true, (58193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [55, 28, 71, 73, 7, 13, 44], ⟨156, true, (41151/250000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (41151/250000)⟩, ⟨59, true, (58193/500000)⟩, ⟨459, true, (284913/1000000)⟩, ⟨139, false, (666869/1000000)⟩, ⟨249, true, (442409/1000000)⟩, ⟨245, true, (378113/1000000)⟩, ⟨356, true, (44083/250000)⟩, ⟨469, true, (48849/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 29, 72, 74, 1, 13, 2], ⟨569, true, (42901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 7, 31, 74, 17, 65, 60], ⟨468, true, (437/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [54, 63, 69, 41, 7, 48, 47], ⟨456, true, (319139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [54, 63, 43, 14, 16, 5], ⟨579, true, (98917/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [52, 0, 62, 64, 9, 8], ⟨247, true, (162287/1000000)⟩⟩, ⟨.polynomial 31, [77, 75, 3], ⟨48, true, (4073/12500)⟩⟩, ⟨.polynomial 49, [1, 46, 66], ⟨245, true, (75627/200000)⟩⟩, ⟨.polynomial 33, [75, 74, 7], ⟨125, true, (87651/250000)⟩⟩]
def state37 : List Endpoint := [⟨125, true, (87651/250000)⟩, ⟨245, true, (75627/200000)⟩, ⟨48, true, (4073/12500)⟩, ⟨247, true, (162287/1000000)⟩, ⟨579, true, (98917/1000000)⟩, ⟨456, true, (319139/1000000)⟩, ⟨468, true, (437/3125)⟩, ⟨569, true, (42901/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨125, true, (87651/250000)⟩, ⟨245, true, (75627/200000)⟩, ⟨48, true, (4073/12500)⟩, ⟨579, true, (98917/1000000)⟩, ⟨456, true, (319139/1000000)⟩, ⟨569, true, (42901/250000)⟩, ⟨156, true, (41151/250000)⟩, ⟨139, false, (666869/1000000)⟩, ⟨249, true, (442409/1000000)⟩, ⟨246, true, (154013/1000000)⟩, ⟨56, true, (154013/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨257, true, (3839/31250)⟩, ⟨234, true, (100093/1000000)⟩, ⟨135, false, (345267/500000)⟩, ⟨134, false, (345267/500000)⟩, ⟨145, true, (154733/500000)⟩, ⟨345, true, (154733/500000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 4, 5, 7, 8, 11, 12, 37, 38, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [40, 38, 5], ⟨259, true, (89401/250000)⟩⟩, ⟨.polynomial 0, [33, 31, 4], ⟨459, true, (284917/1000000)⟩⟩, ⟨.polynomial 50, [3, 32, 10, 34, 23], ⟨247, true, (40573/250000)⟩⟩, ⟨.polynomial 55, [18, 1, 2, 35, 26], ⟨579, true, (3957/40000)⟩⟩, ⟨.polynomial 6, [16, 33, 47, 39, 11], ⟨15, true, (25891/250000)⟩⟩, ⟨.polynomial 15, [21, 11, 42, 45, 16, 9, 27], ⟨356, true, (88169/500000)⟩⟩, ⟨.polynomial 44, [3, 21, 38], ⟨245, true, (18907/50000)⟩⟩, ⟨.polynomial 53, [39, 37, 3], ⟨459, true, (11397/40000)⟩⟩]
def state38 : List Endpoint := [⟨459, true, (11397/40000)⟩, ⟨245, true, (18907/50000)⟩, ⟨356, true, (88169/500000)⟩, ⟨15, true, (25891/250000)⟩, ⟨579, true, (3957/40000)⟩, ⟨247, true, (40573/250000)⟩, ⟨459, true, (284917/1000000)⟩, ⟨259, true, (89401/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 23, [7, 35], ⟨59, true, (29101/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [37, 18, 53, 55, 4, 9, 28], ⟨156, true, (41153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [38, 19, 54, 56, 1, 9, 2], ⟨569, true, (171627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 5, 21, 56, 13, 47, 42], ⟨468, true, (34961/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [36, 45, 51, 26, 5, 32, 31], ⟨456, true, (159571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [36, 45, 28, 10, 12, 5], ⟨579, true, (98927/1000000)⟩⟩, ⟨.polynomial 31, [58, 56, 2], ⟨48, true, (81461/250000)⟩⟩, ⟨.polynomial 34, [55, 53, 4], ⟨259, true, (357627/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (357627/1000000)⟩, ⟨48, true, (81461/250000)⟩, ⟨579, true, (98927/1000000)⟩, ⟨456, true, (159571/500000)⟩, ⟨468, true, (34961/250000)⟩, ⟨569, true, (171627/1000000)⟩, ⟨156, true, (41153/250000)⟩, ⟨59, true, (29101/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [48, 46, 2], ⟨459, true, (284927/1000000)⟩⟩, ⟨.polynomial 55, [32, 0, 1, 49, 40], ⟨579, true, (9893/100000)⟩⟩, ⟨.polynomial 15, [34, 8, 55, 58, 29, 5, 40], ⟨356, true, (8817/50000)⟩⟩, ⟨.polynomial 53, [51, 49, 1], ⟨459, true, (28493/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 1, 30, 65, 5, 56, 51], ⟨468, true, (27969/200000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (27969/200000)⟩, ⟨459, true, (28493/100000)⟩, ⟨356, true, (8817/50000)⟩, ⟨579, true, (9893/100000)⟩, ⟨459, true, (284927/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305209/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-81461/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-357627/1000000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((345267/500000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((345267/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((71507/100000),[]), (1,[3, 12])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-27969/200000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-119209/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[0])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := earSupportTerms (4,5,9,1,0) true (5230369/4000000)
end CoordinateRelation22
def factor22 : Polynomial := [((-2470369/4000000),[5]), ((2470369/4000000),[0]), ((-5230369/4000000),[0, 4]), ((5230369/4000000),[4, 5])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (81461/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((81461/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (357627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((357627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (345267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((345267/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (345267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((345267/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (28493/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((28493/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨468, true, (27969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((27969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := p.order.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have hr := ear_support_clause hs 4 5 9 1 0 true (5337/10000) (3049/10000) (3049/10000) (5230369/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,9) true (5337/10000) (28493/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (28493/100000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    have hU := hb (⟨45, false, (69/100)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((69/100):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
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

def terminalBox : Box := [((33333/250000),(479781/1000000)), ((63703/500000),(215577/500000)), ((134947/250000),(102671/125000)), ((224389/500000),(130791/200000)), ((242403/500000),(807387/1000000)), ((56733/100000),(431639/500000)), ((220179/1000000),(10039/20000)), ((14143/62500),(479781/1000000)), ((146121/250000),(52349/62500)), ((61111/100000),(220/251)), ((771593/1000000),1), ((33333/250000),(337919/1000000)), ((63703/500000),(380367/1000000)), ((149709/200000),1)]

def box0 : Box := [((31/251),(528279/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(334277/500000)), ((115281/250000),(6667/8000)), ((529671/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(64149/100000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(550651/1000000)), ((31/251),(2123/5000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(528279/1000000)⟩, ⟨1,11,false,(550651/1000000)⟩, ⟨2,4,true,(115281/250000)⟩, ⟨2,12,false,(129717/250000)⟩, ⟨3,3,false,(6667/8000)⟩, ⟨4,4,false,(6667/8000)⟩, ⟨5,3,false,(334277/500000)⟩, ⟨5,12,false,(2123/5000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(528279/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(334277/500000)), ((115281/250000),(6667/8000)), ((529671/1000000),(86899/100000)), ((43301/200000),(551099/1000000)), ((43301/200000),(604347/1000000)), ((562589/1000000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(127251/250000)), ((31/251),(2123/5000)), ((88871/125000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(86899/100000)⟩, ⟨6,13,true,(88871/125000)⟩, ⟨7,11,false,(127251/250000)⟩, ⟨8,6,true,(39977/250000)⟩, ⟨9,6,false,(551099/1000000)⟩, ⟨9,7,false,(604347/1000000)⟩, ⟨10,6,true,(43301/200000)⟩, ⟨11,8,true,(562589/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(528279/1000000)), ((999/8000),(528279/1000000)), ((529671/1000000),(829373/1000000)), ((23343/55000),(334277/500000)), ((115281/250000),(829373/1000000)), ((529671/1000000),(108531/125000)), ((43301/200000),(551099/1000000)), ((43301/200000),(102517/200000)), ((562589/1000000),(220/251)), ((5709/10000),(220/251)), ((702049/1000000),1), ((31/251),(470821/1000000)), ((999/8000),(2123/5000)), ((88871/125000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(5709/10000)⟩, ⟨13,7,false,(102517/200000)⟩, ⟨14,2,false,(829373/1000000)⟩, ⟨14,11,false,(470821/1000000)⟩, ⟨15,4,false,(829373/1000000)⟩, ⟨16,5,false,(108531/125000)⟩, ⟨17,12,true,(999/8000)⟩, ⟨18,1,true,(999/8000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((16501/125000),(102517/200000)), ((126317/1000000),(55447/125000)), ((33431/62500),(829373/1000000)), ((212541/500000),(334277/500000)), ((59039/125000),(829373/1000000)), ((17499/31250),(108531/125000)), ((43301/200000),(551099/1000000)), ((43301/200000),(102517/200000)), ((562589/1000000),(220/251)), ((5709/10000),(220/251)), ((702049/1000000),1), ((31/251),(470821/1000000)), ((999/8000),(2123/5000)), ((88871/125000),1)]
def cutGroup3 : List Cut := [⟨19,0,false,(102517/200000)⟩, ⟨20,1,false,(55447/125000)⟩, ⟨20,3,true,(212541/500000)⟩, ⟨21,2,true,(33431/62500)⟩, ⟨21,5,true,(17499/31250)⟩, ⟨22,4,true,(59039/125000)⟩, ⟨23,0,true,(16501/125000)⟩, ⟨24,1,true,(126317/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((16501/125000),(500249/1000000)), ((126317/1000000),(55447/125000)), ((33431/62500),(413291/500000)), ((106937/250000),(334277/500000)), ((60493/125000),(829373/1000000)), ((17499/31250),(108531/125000)), ((43301/200000),(551099/1000000)), ((43301/200000),(102517/200000)), ((562589/1000000),(220/251)), ((5709/10000),(220/251)), ((383013/500000),1), ((132279/1000000),(34271/100000)), ((126317/1000000),(2123/5000)), ((88871/125000),1)]
def cutGroup4 : List Cut := [⟨0,0,false,(500249/1000000)⟩, ⟨1,3,true,(106937/250000)⟩, ⟨1,11,false,(34271/100000)⟩, ⟨25,12,true,(126317/1000000)⟩, ⟨26,11,true,(132279/1000000)⟩, ⟨2,4,true,(60493/125000)⟩, ⟨27,2,false,(413291/500000)⟩, ⟨27,10,true,(383013/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16501/125000),(500249/1000000)), ((126317/1000000),(55447/125000)), ((33431/62500),(413291/500000)), ((106937/250000),(663763/1000000)), ((60493/125000),(812837/1000000)), ((17499/31250),(172907/200000)), ((43301/200000),(51201/100000)), ((112533/500000),(102517/200000)), ((562589/1000000),(54121/62500)), ((5709/10000),(220/251)), ((383013/500000),1), ((132279/1000000),(34271/100000)), ((126317/1000000),(409459/1000000)), ((185691/250000),1)]
def cutGroup5 : List Cut := [⟨4,4,false,(812837/1000000)⟩, ⟨5,3,false,(663763/1000000)⟩, ⟨5,12,false,(409459/1000000)⟩, ⟨6,5,false,(172907/200000)⟩, ⟨6,13,true,(185691/250000)⟩, ⟨9,6,false,(51201/100000)⟩, ⟨28,8,false,(54121/62500)⟩, ⟨29,7,true,(112533/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66403/500000),(500249/1000000)), ((126317/1000000),(55447/125000)), ((33431/62500),(164969/200000)), ((106937/250000),(663763/1000000)), ((60493/125000),(812837/1000000)), ((17499/31250),(172907/200000)), ((219317/1000000),(51201/100000)), ((112533/500000),(49097/100000)), ((145809/250000),(54121/62500)), ((145633/250000),(220/251)), ((383013/500000),1), ((66403/500000),(34271/100000)), ((15887/125000),(409459/1000000)), ((185691/250000),1)]
def cutGroup6 : List Cut := [⟨10,6,true,(219317/1000000)⟩, ⟨11,8,true,(145809/250000)⟩, ⟨12,9,true,(145633/250000)⟩, ⟨13,7,false,(49097/100000)⟩, ⟨30,0,true,(66403/500000)⟩, ⟨31,11,true,(66403/500000)⟩, ⟨14,2,false,(164969/200000)⟩, ⟨17,12,true,(15887/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((26657/200000),(49097/100000)), ((127179/1000000),(439559/1000000)), ((269439/500000),(164969/200000)), ((224389/500000),(663763/1000000)), ((60493/125000),(812837/1000000)), ((70601/125000),(172907/200000)), ((219317/1000000),(51201/100000)), ((112533/500000),(49097/100000)), ((145809/250000),(54121/62500)), ((145633/250000),(220/251)), ((383013/500000),1), ((66403/500000),(34271/100000)), ((15887/125000),(409459/1000000)), ((185691/250000),1)]
def cutGroup7 : List Cut := [⟨18,1,true,(15887/125000)⟩, ⟨19,0,false,(49097/100000)⟩, ⟨20,1,false,(439559/1000000)⟩, ⟨21,2,true,(269439/500000)⟩, ⟨21,5,true,(70601/125000)⟩, ⟨23,0,true,(26657/200000)⟩, ⟨24,1,true,(127179/1000000)⟩, ⟨1,3,true,(224389/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((26657/200000),(49097/100000)), ((127179/1000000),(439559/1000000)), ((269439/500000),(412341/500000)), ((224389/500000),(130791/200000)), ((242403/500000),(807387/1000000)), ((70601/125000),(172907/200000)), ((219317/1000000),(51201/100000)), ((112533/500000),(49097/100000)), ((145809/250000),(54121/62500)), ((145633/250000),(220/251)), ((771593/1000000),1), ((133301/1000000),(337919/1000000)), ((127179/1000000),(409459/1000000)), ((185691/250000),1)]
def cutGroup8 : List Cut := [⟨1,11,false,(337919/1000000)⟩, ⟨25,12,true,(127179/1000000)⟩, ⟨26,11,true,(133301/1000000)⟩, ⟨2,4,true,(242403/500000)⟩, ⟨27,2,false,(412341/500000)⟩, ⟨27,10,true,(771593/1000000)⟩, ⟨4,4,false,(807387/1000000)⟩, ⟨5,3,false,(130791/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((26657/200000),(49097/100000)), ((127179/1000000),(439559/1000000)), ((269439/500000),(412341/500000)), ((224389/500000),(130791/200000)), ((242403/500000),(807387/1000000)), ((70601/125000),(431639/500000)), ((220179/1000000),(10039/20000)), ((14143/62500),(49097/100000)), ((146121/250000),(52349/62500)), ((145633/250000),(220/251)), ((771593/1000000),1), ((133301/1000000),(337919/1000000)), ((127179/1000000),(380367/1000000)), ((149709/200000),1)]
def cutGroup9 : List Cut := [⟨5,12,false,(380367/1000000)⟩, ⟨6,5,false,(431639/500000)⟩, ⟨6,13,true,(149709/200000)⟩, ⟨9,6,false,(10039/20000)⟩, ⟨28,8,false,(52349/62500)⟩, ⟨29,7,true,(14143/62500)⟩, ⟨10,6,true,(220179/1000000)⟩, ⟨11,8,true,(146121/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((33333/250000),(479781/1000000)), ((63703/500000),(439559/1000000)), ((269439/500000),(102671/125000)), ((224389/500000),(130791/200000)), ((242403/500000),(807387/1000000)), ((70601/125000),(431639/500000)), ((220179/1000000),(10039/20000)), ((14143/62500),(479781/1000000)), ((146121/250000),(52349/62500)), ((61111/100000),(220/251)), ((771593/1000000),1), ((33333/250000),(337919/1000000)), ((63703/500000),(380367/1000000)), ((149709/200000),1)]
def cutGroup10 : List Cut := [⟨12,9,true,(61111/100000)⟩, ⟨13,7,false,(479781/1000000)⟩, ⟨30,0,true,(33333/250000)⟩, ⟨31,11,true,(33333/250000)⟩, ⟨14,2,false,(102671/125000)⟩, ⟨17,12,true,(63703/500000)⟩, ⟨18,1,true,(63703/500000)⟩, ⟨19,0,false,(479781/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,1,false,(215577/500000)⟩, ⟨21,2,true,(134947/250000)⟩, ⟨21,5,true,(56733/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  exact coordinate_bounds p hbox hs hstate40


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-41978656469/125000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((454886113/31250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-459902043/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-36849721261/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1554120468153/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-105366607/312500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-120039087/6250000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1767631453/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-3022658632901/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5729340529/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-3261612111/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-70104559/2500000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15280740321/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-134333890161/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-13723982439/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((14322515751/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb20 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨359, false, (136699318471/200000000000)⟩, ⟨134, false, (187571989119/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨259, false, (679981/1000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨234, false, (45381991971/100000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (190642113667/250000000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨349, true, (165812818609/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (6056065751/50000000000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (112149729339/250000000000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨245, true, (64561309697/200000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (470172887639/1000000000000)⟩, ⟨49, true, (101256979071/500000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (189796588331/500000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (423253988697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((423253988697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (66048417953/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((66048417953/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (57117490267/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((57117490267/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (144923879027/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((144923879027/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (136699318471/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((136699318471/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (187571989119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((187571989119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (49616775381/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((49616775381/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (398172055623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((398172055623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (679981/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((679981/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (377973835887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((377973835887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (418304496931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((418304496931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (346981/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((346981/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (149770531859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((149770531859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (45381991971/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((45381991971/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (364973/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((364973/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (294674455551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((294674455551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (520623/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((520623/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (190642113667/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((190642113667/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (37472142883/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((37472142883/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (204875971327/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((204875971327/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (38927621877/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((38927621877/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (611663444973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((611663444973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (138719204199/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((138719204199/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (720381867/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-720381867/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (123080812251/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-123080812251/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (165812818609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-165812818609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (6056065751/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-6056065751/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (7343049701/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-7343049701/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (112149729339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-112149729339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (32263489437/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-32263489437/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (64561309697/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-64561309697/200000000000))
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
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (470172887639/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-470172887639/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (101256979071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-101256979071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (189796588331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-189796588331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (256704340529/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-256704340529/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 1 0 4 6 8
def clause : Clause := [[(-1,[46, 158]), (-1,[468, 15]), (-1,[68, 145]), (1,[48, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 4 2 3 5 8
def clause : Clause := [[(-1,[235, 48]), (-1,[358, 24]), (1,[258, 34]), (-1,[238, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [[(-1,[245]), (1,[258]), (-1,[248]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [[(-1,[24, 68]), (1,[26, 48]), (-1,[28, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(1,[245, 579]), (-1,[257, 459]), (-1,[259, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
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
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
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
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 65, 41], ⟨34, true, (307121/1000000)⟩⟩, ⟨.polynomial 1, [72, 59, 71, 62, 20], ⟨15, true, (96639/1000000)⟩⟩, ⟨.polynomial 2, [68, 59, 67, 64, 19], ⟨56, true, (30359/200000)⟩⟩, ⟨.polynomial 3, [74, 43, 71, 46, 25], ⟨358, true, (59159/500000)⟩⟩, ⟨.polynomial 4, [60, 44, 58, 46, 7], ⟨234, true, (60077/500000)⟩⟩, ⟨.polynomial 4, [61, 45, 59, 47, 19], ⟨138, true, (153481/1000000)⟩⟩, ⟨.polynomial 5, [60, 45, 59, 46, 20], ⟨389, true, (125133/1000000)⟩⟩, ⟨.polynomial 6, [59, 34, 57, 38, 7], ⟨247, true, (84749/500000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (84749/500000)⟩, ⟨389, true, (125133/1000000)⟩, ⟨138, true, (153481/1000000)⟩, ⟨234, true, (60077/500000)⟩, ⟨358, true, (59159/500000)⟩, ⟨56, true, (30359/200000)⟩, ⟨15, true, (96639/1000000)⟩, ⟨34, true, (307121/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [51, 35, 47, 39, 8], ⟨347, true, (13417/100000)⟩⟩, ⟨.polynomial 8, [80, 40, 75, 46, 15], ⟨57, true, (167381/1000000)⟩⟩, ⟨.polynomial 9, [76, 35, 8, 39, 11], ⟨59, true, (58919/500000)⟩⟩, ⟨.polynomial 10, [49, 42, 48, 44, 17], ⟨157, true, (72287/500000)⟩⟩, ⟨.polynomial 11, [55, 37, 50, 41, 13], ⟨359, true, (309063/1000000)⟩⟩, ⟨.polynomial 12, [50, 42, 0, 44, 19], ⟨579, true, (6889/62500)⟩⟩, ⟨.polynomial 13, [84, 39, 72, 52, 16], ⟨15, true, (31397/250000)⟩⟩, ⟨.polynomial 13, [85, 40, 73, 53, 31], ⟨139, true, (24343/200000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (24343/200000)⟩, ⟨15, true, (31397/250000)⟩, ⟨579, true, (6889/62500)⟩, ⟨359, true, (309063/1000000)⟩, ⟨157, true, (72287/500000)⟩, ⟨59, true, (58919/500000)⟩, ⟨57, true, (167381/1000000)⟩, ⟨347, true, (13417/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [75, 41, 74, 42, 32], ⟨189, true, (20173/200000)⟩⟩, ⟨.polynomial 15, [67, 42, 63, 46, 25], ⟨149, true, (12439/125000)⟩⟩, ⟨.polynomial 16, [67, 81, 63, 84, 66, 83, 42], ⟨569, true, (5773/40000)⟩⟩, ⟨.polynomial 17, [55, 81, 54, 4, 13, 16, 40], ⟨168, true, (96037/1000000)⟩⟩, ⟨.polynomial 18, [63, 65, 49, 75, 59, 69, 24], ⟨246, true, (60523/500000)⟩⟩, ⟨.polynomial 19, [86, 15, 78, 63, 85, 57, 41], ⟨468, true, (139981/1000000)⟩⟩, ⟨.polynomial 20, [93, 49, 11, 13, 89, 53, 26], ⟨47, true, (2619/20000)⟩⟩, ⟨.polynomial 21, [61, 50, 48, 14, 7, 54, 27], ⟨147, true, (25451/250000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (25451/250000)⟩, ⟨47, true, (2619/20000)⟩, ⟨468, true, (139981/1000000)⟩, ⟨246, true, (60523/500000)⟩, ⟨168, true, (96037/1000000)⟩, ⟨569, true, (5773/40000)⟩, ⟨149, true, (12439/125000)⟩, ⟨189, true, (20173/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [89, 50, 2, 9, 81, 57, 41], ⟨156, true, (147947/1000000)⟩⟩, ⟨.polynomial 23, [20, 0, 67, 74, 81, 57, 35], ⟨356, true, (166533/1000000)⟩⟩, ⟨.polynomial 24, [21, 14, 77, 63, 82, 57, 31], ⟨257, true, (121721/1000000)⟩⟩, ⟨.polynomial 25, [99, 92, 6], ⟨24, true, (153523/500000)⟩⟩, ⟨.polynomial 26, [5, 18, 59], ⟨45, true, (391331/1000000)⟩⟩, ⟨.polynomial 27, [94, 86, 7], ⟨48, true, (325981/1000000)⟩⟩, ⟨.polynomial 28, [22, 3, 61], ⟨245, true, (384219/1000000)⟩⟩, ⟨.polynomial 29, [80, 76, 12], ⟨259, true, (13213/40000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (13213/40000)⟩, ⟨245, true, (384219/1000000)⟩, ⟨48, true, (325981/1000000)⟩, ⟨45, true, (391331/1000000)⟩, ⟨24, true, (153523/500000)⟩, ⟨257, true, (121721/1000000)⟩, ⟨356, true, (166533/1000000)⟩, ⟨156, true, (147947/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [23, 69, 63], ⟨345, true, (32017/100000)⟩⟩, ⟨.polynomial 31, [64, 9, 21], ⟨145, true, (169689/500000)⟩⟩, ⟨.polynomial 32, [65, 61, 20], ⟨459, true, (9257/31250)⟩⟩, ⟨.polynomial 33, [5, 59], ⟨248, true, (9323/62500)⟩⟩, ⟨.polynomial 34, [4, 59], ⟨59, true, (132819/1000000)⟩⟩, ⟨.polynomial 35, [8, 37], ⟨49, true, (114711/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (330311/500000)⟩⟩, ⟨.polynomial 37, [6], ⟨135, false, (67983/100000)⟩⟩]
def state4 : List Endpoint := [⟨135, false, (67983/100000)⟩, ⟨134, false, (330311/500000)⟩, ⟨49, true, (114711/500000)⟩, ⟨59, true, (132819/1000000)⟩, ⟨248, true, (9323/62500)⟩, ⟨459, true, (9257/31250)⟩, ⟨145, true, (169689/500000)⟩, ⟨345, true, (32017/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 40, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 22, 108, 115, 6, 11, 8], ⟨569, true, (193309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [67, 93, 41, 116, 43, 39, 11], ⟨346, true, (11187/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [68, 94, 42, 117, 15, 9, 75], ⟨468, true, (71181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,3, true⟩, [68, 1, 111, 115, 5, 60], ⟨236, false, (327197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 2, 112, 116, 32, 85, 13], ⟨156, true, (212269/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (212269/1000000)⟩, ⟨236, false, (327197/1000000)⟩, ⟨468, true, (71181/500000)⟩, ⟨346, true, (11187/62500)⟩, ⟨569, true, (193309/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨156, true, (212269/1000000)⟩, ⟨236, false, (327197/1000000)⟩, ⟨468, true, (71181/500000)⟩, ⟨569, true, (193309/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (67983/100000)⟩, ⟨134, false, (330311/500000)⟩, ⟨49, true, (114711/500000)⟩, ⟨248, true, (9323/62500)⟩, ⟨459, true, (9257/31250)⟩, ⟨145, true, (169689/500000)⟩, ⟨345, true, (32017/100000)⟩, ⟨245, true, (384219/1000000)⟩, ⟨45, true, (391331/1000000)⟩, ⟨24, true, (153523/500000)⟩, ⟨257, true, (121721/1000000)⟩, ⟨356, true, (166533/1000000)⟩, ⟨147, true, (25451/250000)⟩, ⟨47, true, (2619/20000)⟩, ⟨246, true, (60523/500000)⟩, ⟨168, true, (96037/1000000)⟩, ⟨149, true, (12439/125000)⟩, ⟨189, true, (20173/200000)⟩, ⟨139, true, (24343/200000)⟩, ⟨15, true, (31397/250000)⟩, ⟨359, true, (309063/1000000)⟩, ⟨157, true, (72287/500000)⟩, ⟨57, true, (167381/1000000)⟩, ⟨347, true, (13417/100000)⟩, ⟨247, true, (84749/500000)⟩, ⟨389, true, (125133/1000000)⟩, ⟨138, true, (153481/1000000)⟩, ⟨234, true, (60077/500000)⟩, ⟨358, true, (59159/500000)⟩, ⟨56, true, (30359/200000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨359, false, (136699318471/200000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨234, false, (45381991971/100000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨349, true, (165812818609/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (112149729339/250000000000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (470172887639/1000000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 97, 98, 99, 102, 104, 105, 106, 108, 110, 113, 117, 118, 119, 120, 121, 122] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 18, 36, 84, 80, 25, 59], ⟨169, true, (49159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 66, 82, 85, 16, 14, 13], ⟨456, true, (334187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [56, 67, 83, 86, 31, 68, 30], ⟨567, true, (112537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [56, 66, 32, 23, 61, 60], ⟨27, false, (515447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 6, 83, 87, 19, 86], ⟨56, true, (38473/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [57, 7, 84, 88, 61, 74], ⟨346, false, (38371/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [58, 8, 85, 89, 61, 19, 41], ⟨356, false, (448397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [59, 9, 86, 90, 60, 12], ⟨456, false, (15249/31250)⟩⟩]
def state6 : List Endpoint := [⟨456, false, (15249/31250)⟩, ⟨356, false, (448397/1000000)⟩, ⟨346, false, (38371/100000)⟩, ⟨56, true, (38473/250000)⟩, ⟨27, false, (515447/1000000)⟩, ⟨567, true, (112537/1000000)⟩, ⟨456, true, (334187/1000000)⟩, ⟨169, true, (49159/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 30, 87, 89, 97, 86, 85], ⟨236, true, (116697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [57, 74, 82, 0, 40, 39, 28], ⟨467, true, (117337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [58, 75, 83, 1, 81, 42, 34], ⟨689, true, (26457/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 75, 83, 2, 99, 96, 91], ⟨16, true, (58963/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [56, 12, 85, 86, 46, 25, 82], ⟨346, true, (93897/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [57, 13, 86, 87, 90, 48, 46], ⟨368, true, (20711/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [56, 77, 80, 44, 70, 69], ⟨37, false, (314519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [57, 78, 81, 45, 101, 30], ⟨57, true, (169581/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (169581/1000000)⟩, ⟨37, false, (314519/500000)⟩, ⟨368, true, (20711/200000)⟩, ⟨346, true, (93897/500000)⟩, ⟨16, true, (58963/500000)⟩, ⟨689, true, (26457/200000)⟩, ⟨467, true, (117337/1000000)⟩, ⟨236, true, (116697/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [58, 79, 82, 46, 7, 37, 90], ⟨267, true, (51349/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [59, 80, 83, 47, 84, 29], ⟨157, true, (155891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [60, 81, 84, 48, 45, 29], ⟨579, true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [61, 82, 85, 49, 44, 42, 78], ⟨179, true, (49801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 2, 39, 83, 103, 15, 8], ⟨67, true, (109119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [59, 3, 40, 84, 34, 91], ⟨347, true, (72201/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,6, false⟩, [14, 19, 12, 85, 16, 15], ⟨367, false, (348021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [60, 4, 84, 86, 38, 32], ⟨47, true, (27279/200000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (27279/200000)⟩, ⟨367, false, (348021/1000000)⟩, ⟨347, true, (72201/500000)⟩, ⟨67, true, (109119/1000000)⟩, ⟨179, true, (49801/500000)⟩, ⟨579, true, (28363/250000)⟩, ⟨157, true, (155891/1000000)⟩, ⟨267, true, (51349/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨47, true, (27279/200000)⟩, ⟨367, false, (348021/1000000)⟩, ⟨347, true, (72201/500000)⟩, ⟨67, true, (109119/1000000)⟩, ⟨179, true, (49801/500000)⟩, ⟨579, true, (28363/250000)⟩, ⟨157, true, (155891/1000000)⟩, ⟨267, true, (51349/500000)⟩, ⟨57, true, (169581/1000000)⟩, ⟨37, false, (314519/500000)⟩, ⟨368, true, (20711/200000)⟩, ⟨346, true, (93897/500000)⟩, ⟨16, true, (58963/500000)⟩, ⟨689, true, (26457/200000)⟩, ⟨236, true, (116697/1000000)⟩, ⟨356, false, (448397/1000000)⟩, ⟨27, false, (515447/1000000)⟩, ⟨456, true, (334187/1000000)⟩, ⟨169, true, (49159/500000)⟩, ⟨236, false, (327197/1000000)⟩, ⟨468, true, (71181/500000)⟩, ⟨569, true, (193309/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (67983/100000)⟩, ⟨134, false, (330311/500000)⟩, ⟨248, true, (9323/62500)⟩, ⟨245, true, (384219/1000000)⟩, ⟨24, true, (153523/500000)⟩, ⟨257, true, (121721/1000000)⟩, ⟨147, true, (25451/250000)⟩, ⟨168, true, (96037/1000000)⟩, ⟨15, true, (31397/250000)⟩, ⟨234, true, (60077/500000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨359, false, (136699318471/200000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨234, false, (45381991971/100000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨349, true, (165812818609/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (112149729339/250000000000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 38, 40, 41, 43, 46, 50, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 107, 108, 110, 111, 112, 113] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [35, 5, 58, 60, 28, 71], ⟨247, true, (182991/1000000)⟩⟩, ⟨.polynomial 0, [78, 77, 12], ⟨34, true, (186897/500000)⟩⟩, ⟨.polynomial 41, [79, 14, 64], ⟨13, true, (151963/500000)⟩⟩, ⟨.polynomial 42, [3, 11, 63], ⟨45, true, (6234/15625)⟩⟩, ⟨.polynomial 43, [80, 78, 24], ⟨48, true, (164181/500000)⟩⟩, ⟨.polynomial 44, [17, 79, 37], ⟨18, true, (306963/1000000)⟩⟩, ⟨.polynomial 45, [20, 75, 68], ⟨123, true, (302697/1000000)⟩⟩, ⟨.polynomial 46, [21, 75, 68], ⟨239, true, (302697/1000000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (302697/1000000)⟩, ⟨123, true, (302697/1000000)⟩, ⟨18, true, (306963/1000000)⟩, ⟨48, true, (164181/500000)⟩, ⟨45, true, (6234/15625)⟩, ⟨13, true, (151963/500000)⟩, ⟨34, true, (186897/500000)⟩, ⟨247, true, (182991/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [7, 38, 68], ⟨245, true, (24857/62500)⟩⟩, ⟨.polynomial 48, [79, 77, 30], ⟨259, true, (379309/1000000)⟩⟩, ⟨.polynomial 49, [12, 73, 70], ⟨345, true, (165201/500000)⟩⟩, ⟨.polynomial 50, [71, 42, 17], ⟨145, true, (70139/200000)⟩⟩, ⟨.polynomial 51, [72, 70, 17], ⟨459, true, (74863/250000)⟩⟩, ⟨.polynomial 52, [47, 77, 6, 2, 39], ⟨235, true, (120467/500000)⟩⟩, ⟨.polynomial 4, [7, 80, 87, 81, 52], ⟨234, true, (24791/200000)⟩⟩, ⟨.polynomial 4, [8, 81, 88, 82, 62], ⟨138, true, (158337/1000000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (158337/1000000)⟩, ⟨234, true, (24791/200000)⟩, ⟨235, true, (120467/500000)⟩, ⟨459, true, (74863/250000)⟩, ⟨145, true, (70139/200000)⟩, ⟨345, true, (165201/500000)⟩, ⟨259, true, (379309/1000000)⟩, ⟨245, true, (24857/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [89, 81, 8, 82, 63], ⟨389, true, (129989/1000000)⟩⟩, ⟨.polynomial 53, [6, 1, 83, 81, 43], ⟨358, true, (148497/1000000)⟩⟩, ⟨.polynomial 6, [9, 76, 89, 78, 53], ⟨247, true, (46489/250000)⟩⟩, ⟨.polynomial 54, [8, 50, 86, 79, 55], ⟨347, true, (146373/1000000)⟩⟩, ⟨.polynomial 8, [98, 80, 16, 83, 60], ⟨57, true, (85507/500000)⟩⟩, ⟨.polynomial 9, [17, 77, 54, 8, 57], ⟨59, true, (35349/250000)⟩⟩, ⟨.polynomial 10, [86, 82, 85, 10, 62], ⟨157, true, (39503/250000)⟩⟩, ⟨.polynomial 11, [12, 79, 87, 10, 59], ⟨359, true, (168583/500000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (168583/500000)⟩, ⟨157, true, (39503/250000)⟩, ⟨59, true, (35349/250000)⟩, ⟨57, true, (85507/500000)⟩, ⟨347, true, (146373/1000000)⟩, ⟨247, true, (46489/250000)⟩, ⟨358, true, (148497/1000000)⟩, ⟨389, true, (129989/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [87, 11, 0, 84, 64], ⟨579, true, (4773/40000)⟩⟩, ⟨.polynomial 55, [22, 13, 58, 92, 50], ⟨14, true, (243599/1000000)⟩⟩, ⟨.polynomial 13, [23, 82, 101, 90, 63], ⟨15, true, (129647/1000000)⟩⟩, ⟨.polynomial 13, [24, 83, 102, 91, 76], ⟨139, true, (125649/1000000)⟩⟩, ⟨.polynomial 14, [22, 84, 103, 85, 77], ⟨189, true, (105277/1000000)⟩⟩, ⟨.polynomial 56, [96, 85, 1, 17, 54], ⟨149, true, (64553/500000)⟩⟩, ⟨.polynomial 57, [16, 25, 12, 59, 103, 26, 83], ⟨258, true, (259799/1000000)⟩⟩, ⟨.polynomial 58, [93, 26, 41, 5, 15, 107, 84], ⟨168, true, (113173/1000000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (113173/1000000)⟩, ⟨258, true, (259799/1000000)⟩, ⟨149, true, (64553/500000)⟩, ⟨189, true, (105277/1000000)⟩, ⟨139, true, (125649/1000000)⟩, ⟨15, true, (129647/1000000)⟩, ⟨14, true, (243599/1000000)⟩, ⟨579, true, (4773/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [21, 44, 20, 109, 96, 108, 58], ⟨56, true, (22207/125000)⟩⟩, ⟨.polynomial 60, [89, 110, 5, 0, 9, 45, 58], ⟨69, true, (104043/1000000)⟩⟩, ⟨.polynomial 61, [110, 3, 108, 25, 29, 104, 88], ⟨468, true, (18737/125000)⟩⟩, ⟨.polynomial 62, [97, 25, 53, 21, 7, 105, 77], ⟨369, true, (93457/1000000)⟩⟩, ⟨.polynomial 63, [25, 105, 24, 50, 103, 106, 61], ⟨246, true, (84843/500000)⟩⟩, ⟨.polynomial 64, [33, 9, 24, 34, 15, 104, 62], ⟨49, true, (152679/500000)⟩⟩, ⟨.polynomial 65, [55, 10, 59, 105, 25, 100, 63], ⟨469, true, (236361/1000000)⟩⟩, ⟨.polynomial 66, [117, 70, 12, 19, 36, 99, 64], ⟨47, true, (146373/1000000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (146373/1000000)⟩, ⟨469, true, (236361/1000000)⟩, ⟨49, true, (152679/500000)⟩, ⟨246, true, (84843/500000)⟩, ⟨369, true, (93457/1000000)⟩, ⟨468, true, (18737/125000)⟩, ⟨69, true, (104043/1000000)⟩, ⟨56, true, (22207/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨47, true, (146373/1000000)⟩, ⟨469, true, (236361/1000000)⟩, ⟨49, true, (152679/500000)⟩, ⟨246, true, (84843/500000)⟩, ⟨369, true, (93457/1000000)⟩, ⟨468, true, (18737/125000)⟩, ⟨69, true, (104043/1000000)⟩, ⟨56, true, (22207/125000)⟩, ⟨168, true, (113173/1000000)⟩, ⟨149, true, (64553/500000)⟩, ⟨189, true, (105277/1000000)⟩, ⟨139, true, (125649/1000000)⟩, ⟨15, true, (129647/1000000)⟩, ⟨579, true, (4773/40000)⟩, ⟨359, true, (168583/500000)⟩, ⟨157, true, (39503/250000)⟩, ⟨57, true, (85507/500000)⟩, ⟨347, true, (146373/1000000)⟩, ⟨247, true, (46489/250000)⟩, ⟨389, true, (129989/1000000)⟩, ⟨138, true, (158337/1000000)⟩, ⟨234, true, (24791/200000)⟩, ⟨235, true, (120467/500000)⟩, ⟨345, true, (165201/500000)⟩, ⟨259, true, (379309/1000000)⟩, ⟨123, true, (302697/1000000)⟩, ⟨13, true, (151963/500000)⟩, ⟨34, true, (186897/500000)⟩, ⟨367, false, (348021/1000000)⟩, ⟨67, true, (109119/1000000)⟩, ⟨179, true, (49801/500000)⟩, ⟨267, true, (51349/500000)⟩, ⟨37, false, (314519/500000)⟩, ⟨16, true, (58963/500000)⟩, ⟨689, true, (26457/200000)⟩, ⟨236, true, (116697/1000000)⟩, ⟨356, false, (448397/1000000)⟩, ⟨27, false, (515447/1000000)⟩, ⟨236, false, (327197/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (330311/500000)⟩, ⟨248, true, (9323/62500)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨359, false, (136699318471/200000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨234, false, (45381991971/100000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 29, 30, 33, 37, 38, 41, 43, 44, 47, 49, 52, 53, 54, 55, 56, 59, 62, 63, 64, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [72, 67, 65, 17, 11, 69, 48], ⟨147, true, (13/125)⟩⟩, ⟨.polynomial 24, [22, 16, 79, 72, 26, 70, 43], ⟨257, true, (36233/250000)⟩⟩, ⟨.polynomial 67, [25, 32, 74, 69, 76, 15, 47], ⟨379, true, (255063/1000000)⟩⟩, ⟨.polynomial 25, [88, 85, 6], ⟨24, true, (177843/500000)⟩⟩, ⟨.polynomial 68, [87, 10, 8], ⟨39, true, (581/2000)⟩⟩, ⟨.polynomial 26, [5, 21, 74], ⟨45, true, (410387/1000000)⟩⟩, ⟨.polynomial 27, [88, 86, 11], ⟨48, true, (41987/125000)⟩⟩, ⟨.polynomial 69, [87, 13, 41], ⟨89, true, (20583/62500)⟩⟩]
def state14 : List Endpoint := [⟨89, true, (20583/62500)⟩, ⟨48, true, (41987/125000)⟩, ⟨45, true, (410387/1000000)⟩, ⟨39, true, (581/2000)⟩, ⟨24, true, (177843/500000)⟩, ⟨379, true, (255063/1000000)⟩, ⟨257, true, (36233/250000)⟩, ⟨147, true, (13/125)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [46, 85, 44], ⟨235, false, (341297/500000)⟩⟩, ⟨.polynomial 71, [44, 84, 13], ⟨239, true, (151577/500000)⟩⟩, ⟨.polynomial 28, [28, 8, 79], ⟨245, true, (26493/62500)⟩⟩, ⟨.polynomial 72, [0, 54, 51], ⟨258, true, (40507/125000)⟩⟩, ⟨.polynomial 73, [15, 87, 13], ⟨249, true, (499047/1000000)⟩⟩, ⟨.polynomial 30, [30, 84, 82], ⟨345, true, (332373/1000000)⟩⟩, ⟨.polynomial 31, [83, 13, 29], ⟨145, true, (88753/250000)⟩⟩, ⟨.polynomial 32, [84, 82, 28], ⟨459, true, (12213/40000)⟩⟩]
def state15 : List Endpoint := [⟨459, true, (12213/40000)⟩, ⟨145, true, (88753/250000)⟩, ⟨345, true, (332373/1000000)⟩, ⟨249, true, (499047/1000000)⟩, ⟨258, true, (40507/125000)⟩, ⟨245, true, (26493/62500)⟩, ⟨239, true, (151577/500000)⟩, ⟨235, false, (341297/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [56], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 75, [13, 76], ⟨28, true, (174671/1000000)⟩⟩, ⟨.polynomial 33, [11, 82], ⟨248, true, (30741/200000)⟩⟩, ⟨.polynomial 34, [43, 82], ⟨59, true, (30503/200000)⟩⟩, ⟨.polynomial 76, [17, 48], ⟨679, true, (168291/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨134, false, (161247/250000)⟩⟩, ⟨.polynomial 37, [8], ⟨135, false, (667627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [87, 26, 105, 108, 64, 79], ⟨236, false, (157561/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, false, (157561/500000)⟩, ⟨135, false, (667627/1000000)⟩, ⟨134, false, (161247/250000)⟩, ⟨679, true, (168291/1000000)⟩, ⟨59, true, (30503/200000)⟩, ⟨248, true, (30741/200000)⟩, ⟨28, true, (174671/1000000)⟩, ⟨358, true, (1/5)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [88, 27, 106, 109, 4, 48, 8], ⟨569, true, (108069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [88, 102, 32, 110, 52, 46, 11], ⟨346, true, (19363/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [63, 57, 55, 111, 19, 7, 94], ⟨468, true, (30849/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [89, 1, 109, 110, 39, 99, 12], ⟨156, true, (4349/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [90, 2, 110, 111, 109, 39, 37], ⟨169, true, (51633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 99, 62, 112, 21, 48, 39], ⟨689, true, (144891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [89, 3, 110, 112, 26, 12], ⟨26, true, (47369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [90, 4, 111, 113, 33, 23], ⟨69, true, (907/8000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (907/8000)⟩, ⟨26, true, (47369/500000)⟩, ⟨689, true, (144891/1000000)⟩, ⟨169, true, (51633/500000)⟩, ⟨156, true, (4349/20000)⟩, ⟨468, true, (30849/200000)⟩, ⟨346, true, (19363/100000)⟩, ⟨569, true, (108069/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨69, true, (907/8000)⟩, ⟨26, true, (47369/500000)⟩, ⟨689, true, (144891/1000000)⟩, ⟨169, true, (51633/500000)⟩, ⟨156, true, (4349/20000)⟩, ⟨468, true, (30849/200000)⟩, ⟨346, true, (19363/100000)⟩, ⟨569, true, (108069/500000)⟩, ⟨236, false, (157561/500000)⟩, ⟨135, false, (667627/1000000)⟩, ⟨134, false, (161247/250000)⟩, ⟨679, true, (168291/1000000)⟩, ⟨59, true, (30503/200000)⟩, ⟨248, true, (30741/200000)⟩, ⟨28, true, (174671/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, true, (12213/40000)⟩, ⟨145, true, (88753/250000)⟩, ⟨345, true, (332373/1000000)⟩, ⟨249, true, (499047/1000000)⟩, ⟨258, true, (40507/125000)⟩, ⟨245, true, (26493/62500)⟩, ⟨239, true, (151577/500000)⟩, ⟨235, false, (341297/500000)⟩, ⟨45, true, (410387/1000000)⟩, ⟨39, true, (581/2000)⟩, ⟨257, true, (36233/250000)⟩, ⟨147, true, (13/125)⟩, ⟨49, true, (152679/500000)⟩, ⟨246, true, (84843/500000)⟩, ⟨369, true, (93457/1000000)⟩, ⟨168, true, (113173/1000000)⟩, ⟨149, true, (64553/500000)⟩, ⟨15, true, (129647/1000000)⟩, ⟨359, true, (168583/500000)⟩, ⟨347, true, (146373/1000000)⟩, ⟨138, true, (158337/1000000)⟩, ⟨234, true, (24791/200000)⟩, ⟨235, true, (120467/500000)⟩, ⟨123, true, (302697/1000000)⟩, ⟨13, true, (151963/500000)⟩, ⟨37, false, (314519/500000)⟩, ⟨16, true, (58963/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 30, 31, 34, 35, 36, 40, 41, 44, 46, 49, 52, 53, 54, 57, 58, 64, 65, 71, 72, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [58, 5, 78, 80, 60, 18, 15], ⟨356, false, (215813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 32, 79, 43, 85, 40, 78], ⟨236, true, (29929/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 70, 76, 0, 23, 20, 19], ⟨456, true, (351103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 33, 76, 1, 86, 43, 82], ⟨16, true, (60633/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [55, 8, 78, 79, 81, 19, 40], ⟨368, true, (114201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [54, 72, 74, 40, 87, 29], ⟨57, true, (173153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [55, 73, 75, 41, 31, 34, 18], ⟨79, true, (103513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 74, 76, 42, 5, 36, 82], ⟨267, true, (112381/1000000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (112381/1000000)⟩, ⟨79, true, (103513/500000)⟩, ⟨57, true, (173153/1000000)⟩, ⟨368, true, (114201/1000000)⟩, ⟨16, true, (60633/500000)⟩, ⟨456, true, (351103/1000000)⟩, ⟨236, true, (29929/250000)⟩, ⟨356, false, (215813/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 75, 77, 43, 78, 25], ⟨157, true, (158821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [58, 76, 78, 44, 43, 25], ⟨579, true, (60213/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [56, 1, 37, 77, 62, 61], ⟨127, false, (168371/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [57, 2, 38, 78, 29, 83], ⟨347, true, (74067/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [57, 2, 78, 79, 36, 40], ⟨47, true, (157267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [58, 3, 79, 80, 50, 51, 35], ⟨237, true, (189033/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [59, 4, 80, 81, 35, 33], ⟨247, true, (202793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [60, 5, 81, 82, 32, 47], ⟨147, true, (106373/1000000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (106373/1000000)⟩, ⟨247, true, (202793/1000000)⟩, ⟨237, true, (189033/1000000)⟩, ⟨47, true, (157267/1000000)⟩, ⟨347, true, (74067/500000)⟩, ⟨127, false, (168371/250000)⟩, ⟨579, true, (60213/500000)⟩, ⟨157, true, (158821/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 77, [17, 96, 45], ⟨24, true, (22339/62500)⟩⟩, ⟨.polynomial 0, [98, 97, 23], ⟨34, true, (37963/100000)⟩⟩, ⟨.polynomial 41, [99, 14, 86], ⟨13, true, (153633/500000)⟩⟩, ⟨.polynomial 42, [6, 13, 86], ⟨45, true, (21171/50000)⟩⟩, ⟨.polynomial 43, [100, 98, 25], ⟨48, true, (68049/200000)⟩⟩, ⟨.polynomial 44, [17, 99, 52], ⟨18, true, (327439/1000000)⟩⟩, ⟨.polynomial 78, [100, 22, 24], ⟨89, true, (175633/500000)⟩⟩, ⟨.polynomial 45, [21, 97, 91], ⟨123, true, (76429/250000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (76429/250000)⟩, ⟨89, true, (175633/500000)⟩, ⟨18, true, (327439/1000000)⟩, ⟨48, true, (68049/200000)⟩, ⟨45, true, (21171/50000)⟩, ⟨13, true, (153633/500000)⟩, ⟨34, true, (37963/100000)⟩, ⟨24, true, (22339/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [22, 97, 54], ⟨239, true, (306173/1000000)⟩⟩, ⟨.polynomial 47, [10, 51, 92], ⟨245, true, (17629/40000)⟩⟩, ⟨.polynomial 48, [101, 99, 33], ⟨259, true, (201069/500000)⟩⟩, ⟨.polynomial 79, [19, 100, 38], ⟨279, true, (46709/125000)⟩⟩, ⟨.polynomial 49, [16, 97, 95], ⟨345, true, (167067/500000)⟩⟩, ⟨.polynomial 50, [96, 13, 20], ⟨145, true, (179097/500000)⟩⟩, ⟨.polynomial 51, [97, 96, 20], ⟨459, true, (153213/500000)⟩⟩, ⟨.polynomial 80, [14, 109, 45, 111, 89], ⟨26, true, (95049/1000000)⟩⟩]
def state21 : List Endpoint := [⟨26, true, (95049/1000000)⟩, ⟨459, true, (153213/500000)⟩, ⟨145, true, (179097/500000)⟩, ⟨345, true, (167067/500000)⟩, ⟨279, true, (46709/125000)⟩, ⟨259, true, (201069/500000)⟩, ⟨245, true, (17629/40000)⟩, ⟨239, true, (306173/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨26, true, (95049/1000000)⟩, ⟨459, true, (153213/500000)⟩, ⟨145, true, (179097/500000)⟩, ⟨345, true, (167067/500000)⟩, ⟨279, true, (46709/125000)⟩, ⟨259, true, (201069/500000)⟩, ⟨245, true, (17629/40000)⟩, ⟨239, true, (306173/1000000)⟩, ⟨123, true, (76429/250000)⟩, ⟨89, true, (175633/500000)⟩, ⟨18, true, (327439/1000000)⟩, ⟨48, true, (68049/200000)⟩, ⟨45, true, (21171/50000)⟩, ⟨13, true, (153633/500000)⟩, ⟨34, true, (37963/100000)⟩, ⟨237, true, (189033/1000000)⟩, ⟨127, false, (168371/250000)⟩, ⟨267, true, (112381/1000000)⟩, ⟨79, true, (103513/500000)⟩, ⟨368, true, (114201/1000000)⟩, ⟨16, true, (60633/500000)⟩, ⟨456, true, (351103/1000000)⟩, ⟨236, true, (29929/250000)⟩, ⟨356, false, (215813/500000)⟩, ⟨689, true, (144891/1000000)⟩, ⟨169, true, (51633/500000)⟩, ⟨569, true, (108069/500000)⟩, ⟨236, false, (157561/500000)⟩, ⟨135, false, (667627/1000000)⟩, ⟨134, false, (161247/250000)⟩, ⟨59, true, (30503/200000)⟩, ⟨248, true, (30741/200000)⟩, ⟨358, true, (1/5)⟩, ⟨249, true, (499047/1000000)⟩, ⟨258, true, (40507/125000)⟩, ⟨235, false, (341297/500000)⟩, ⟨49, true, (152679/500000)⟩, ⟨149, true, (64553/500000)⟩, ⟨15, true, (129647/1000000)⟩, ⟨359, true, (168583/500000)⟩, ⟨234, true, (24791/200000)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 24, 25, 27, 28, 29, 30, 31, 34, 35, 39, 40, 41, 42, 44, 45, 47, 51, 52, 55, 60, 64, 65, 66, 69, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [79, 9, 36, 77, 57], ⟨69, true, (58647/500000)⟩⟩, ⟨.polynomial 52, [41, 70, 9, 4, 30], ⟨235, true, (25299/100000)⟩⟩, ⟨.polynomial 4, [10, 72, 78, 73, 49], ⟨234, true, (3111/25000)⟩⟩, ⟨.polynomial 82, [79, 42, 10, 35, 38], ⟨389, true, (27129/200000)⟩⟩, ⟨.polynomial 83, [73, 23, 36, 71, 27], ⟨138, true, (173353/1000000)⟩⟩, ⟨.polynomial 84, [17, 70, 41, 71, 49], ⟨47, true, (160131/1000000)⟩⟩, ⟨.polynomial 6, [12, 71, 39, 72, 50], ⟨247, true, (51623/250000)⟩⟩, ⟨.polynomial 85, [10, 44, 78, 8, 52], ⟨349, true, (354181/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (354181/1000000)⟩, ⟨247, true, (51623/250000)⟩, ⟨47, true, (160131/1000000)⟩, ⟨138, true, (173353/1000000)⟩, ⟨389, true, (27129/200000)⟩, ⟨234, true, (3111/25000)⟩, ⟨235, true, (25299/100000)⟩, ⟨69, true, (58647/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [11, 73, 0, 74, 52], ⟨347, true, (3781/25000)⟩⟩, ⟨.polynomial 86, [11, 74, 75, 46, 53], ⟨147, true, (1673/15625)⟩⟩, ⟨.polynomial 8, [91, 76, 22, 78, 58], ⟨57, true, (35119/200000)⟩⟩, ⟨.polynomial 10, [80, 77, 79, 13, 59], ⟨157, true, (79709/500000)⟩⟩, ⟨.polynomial 11, [15, 75, 81, 13, 57], ⟨359, true, (344321/1000000)⟩⟩, ⟨.polynomial 12, [81, 14, 0, 79, 61], ⟨579, true, (121973/1000000)⟩⟩, ⟨.polynomial 55, [27, 16, 52, 85, 42], ⟨14, true, (128057/500000)⟩⟩, ⟨.polynomial 13, [28, 78, 93, 84, 61], ⟨15, true, (13019/100000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (13019/100000)⟩, ⟨14, true, (128057/500000)⟩, ⟨579, true, (121973/1000000)⟩, ⟨359, true, (344321/1000000)⟩, ⟨157, true, (79709/500000)⟩, ⟨57, true, (35119/200000)⟩, ⟨147, true, (1673/15625)⟩, ⟨347, true, (3781/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [29, 79, 94, 85, 72], ⟨139, true, (3943/31250)⟩⟩, ⟨.polynomial 14, [27, 80, 95, 81, 73], ⟨189, true, (27127/250000)⟩⟩, ⟨.polynomial 56, [89, 81, 1, 20, 46], ⟨149, true, (3329/25000)⟩⟩, ⟨.polynomial 58, [86, 30, 38, 4, 14, 98, 79], ⟨168, true, (123647/1000000)⟩⟩, ⟨.polynomial 59, [23, 40, 22, 100, 89, 99, 49], ⟨56, true, (11591/62500)⟩⟩, ⟨.polynomial 61, [100, 55, 98, 27, 32, 95, 82], ⟨468, true, (168013/1000000)⟩⟩, ⟨.polynomial 63, [25, 95, 24, 44, 93, 96, 50], ⟨246, true, (88119/500000)⟩⟩, ⟨.polynomial 87, [90, 27, 48, 38, 6, 40, 39], ⟨369, true, (50819/500000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (50819/500000)⟩, ⟨246, true, (88119/500000)⟩, ⟨468, true, (168013/1000000)⟩, ⟨56, true, (11591/62500)⟩, ⟨168, true, (123647/1000000)⟩, ⟨149, true, (3329/25000)⟩, ⟨189, true, (27127/250000)⟩, ⟨139, true, (3943/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [36, 7, 25, 37, 54, 95, 52], ⟨49, true, (328409/1000000)⟩⟩, ⟨.polynomial 65, [46, 8, 51, 96, 26, 92, 53], ⟨469, true, (4081/15625)⟩⟩, ⟨.polynomial 24, [23, 14, 101, 94, 34, 92, 55], ⟨257, true, (14927/100000)⟩⟩, ⟨.polynomial 25, [27, 106, 4], ⟨24, true, (364287/1000000)⟩⟩, ⟨.polynomial 68, [108, 27, 4], ⟨39, true, (77983/250000)⟩⟩, ⟨.polynomial 26, [23, 18, 95], ⟨45, true, (214363/500000)⟩⟩, ⟨.polynomial 27, [109, 107, 8], ⟨48, true, (354013/1000000)⟩⟩, ⟨.polynomial 69, [108, 30, 55], ⟨89, true, (71037/200000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (71037/200000)⟩, ⟨48, true, (354013/1000000)⟩, ⟨45, true, (214363/500000)⟩, ⟨39, true, (77983/250000)⟩, ⟨24, true, (364287/1000000)⟩, ⟨257, true, (14927/100000)⟩, ⟨469, true, (4081/15625)⟩, ⟨49, true, (328409/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨89, true, (71037/200000)⟩, ⟨48, true, (354013/1000000)⟩, ⟨45, true, (214363/500000)⟩, ⟨39, true, (77983/250000)⟩, ⟨24, true, (364287/1000000)⟩, ⟨257, true, (14927/100000)⟩, ⟨469, true, (4081/15625)⟩, ⟨49, true, (328409/1000000)⟩, ⟨369, true, (50819/500000)⟩, ⟨246, true, (88119/500000)⟩, ⟨468, true, (168013/1000000)⟩, ⟨56, true, (11591/62500)⟩, ⟨168, true, (123647/1000000)⟩, ⟨149, true, (3329/25000)⟩, ⟨189, true, (27127/250000)⟩, ⟨139, true, (3943/31250)⟩, ⟨15, true, (13019/100000)⟩, ⟨579, true, (121973/1000000)⟩, ⟨359, true, (344321/1000000)⟩, ⟨157, true, (79709/500000)⟩, ⟨147, true, (1673/15625)⟩, ⟨347, true, (3781/25000)⟩, ⟨349, true, (354181/1000000)⟩, ⟨247, true, (51623/250000)⟩, ⟨138, true, (173353/1000000)⟩, ⟨389, true, (27129/200000)⟩, ⟨234, true, (3111/25000)⟩, ⟨235, true, (25299/100000)⟩, ⟨26, true, (95049/1000000)⟩, ⟨279, true, (46709/125000)⟩, ⟨259, true, (201069/500000)⟩, ⟨123, true, (76429/250000)⟩, ⟨13, true, (153633/500000)⟩, ⟨34, true, (37963/100000)⟩, ⟨79, true, (103513/500000)⟩, ⟨16, true, (60633/500000)⟩, ⟨236, true, (29929/250000)⟩, ⟨356, false, (215813/500000)⟩, ⟨236, false, (157561/500000)⟩, ⟨248, true, (30741/200000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 32, 36, 37, 40, 45, 46, 50, 52, 54, 55, 59, 63, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [38, 74, 37], ⟨235, false, (163437/250000)⟩⟩, ⟨.polynomial 71, [37, 73, 9], ⟨239, true, (157177/500000)⟩⟩, ⟨.polynomial 28, [25, 7, 68], ⟨245, true, (224381/500000)⟩⟩, ⟨.polynomial 72, [0, 42, 46], ⟨258, true, (353467/1000000)⟩⟩, ⟨.polynomial 73, [13, 76, 10], ⟨249, true, (265211/500000)⟩⟩, ⟨.polynomial 30, [26, 73, 71], ⟨345, true, (8431/25000)⟩⟩, ⟨.polynomial 31, [72, 26, 25], ⟨145, true, (35949/100000)⟩⟩, ⟨.polynomial 32, [73, 72, 24], ⟨459, true, (307973/1000000)⟩⟩]
def state26 : List Endpoint := [⟨459, true, (307973/1000000)⟩, ⟨145, true, (35949/100000)⟩, ⟨345, true, (8431/25000)⟩, ⟨249, true, (265211/500000)⟩, ⟨258, true, (353467/1000000)⟩, ⟨245, true, (224381/500000)⟩, ⟨239, true, (157177/500000)⟩, ⟨235, false, (163437/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [12, 65], ⟨28, true, (89447/500000)⟩⟩, ⟨.polynomial 33, [10, 71], ⟨248, true, (32399/200000)⟩⟩, ⟨.polynomial 34, [40, 71], ⟨59, true, (32339/200000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (64051/100000)⟩⟩, ⟨.polynomial 37, [6], ⟨135, false, (16569/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 22, 92, 41, 2, 43, 5], ⟨569, true, (227051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [76, 23, 93, 42, 48, 43, 79], ⟨679, true, (88129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [76, 89, 26, 43, 48, 41, 9], ⟨346, true, (49077/250000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (49077/250000)⟩, ⟨679, true, (88129/500000)⟩, ⟨569, true, (227051/1000000)⟩, ⟨135, false, (16569/25000)⟩, ⟨134, false, (64051/100000)⟩, ⟨59, true, (32339/200000)⟩, ⟨248, true, (32399/200000)⟩, ⟨28, true, (89447/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 0, 95, 96, 32, 85, 9], ⟨156, true, (437/2000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [77, 1, 96, 97, 95, 32, 30], ⟨169, true, (2079/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 85, 53, 98, 18, 43, 32], ⟨689, true, (7613/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [76, 29, 96, 98, 23, 10], ⟨26, true, (97029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [77, 30, 97, 99, 27, 20], ⟨69, true, (122111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [78, 31, 98, 100, 80, 15, 61], ⟨356, false, (430757/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [77, 34, 99, 57, 105, 53, 98], ⟨236, true, (120101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [77, 90, 96, 0, 20, 17, 16], ⟨456, true, (89753/250000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (89753/250000)⟩, ⟨236, true, (120101/1000000)⟩, ⟨356, false, (430757/1000000)⟩, ⟨69, true, (122111/1000000)⟩, ⟨26, true, (97029/1000000)⟩, ⟨689, true, (7613/50000)⟩, ⟨169, true, (2079/20000)⟩, ⟨156, true, (437/2000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [77, 32, 96, 1, 106, 56, 102], ⟨16, true, (60857/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [75, 8, 98, 99, 101, 65, 49], ⟨368, true, (7253/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [74, 92, 94, 47, 107, 28], ⟨57, true, (17659/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [75, 93, 95, 48, 30, 34, 16], ⟨79, true, (221103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 94, 96, 49, 5, 37, 102], ⟨267, true, (113681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [77, 95, 97, 50, 98, 22], ⟨157, true, (7983/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [78, 96, 98, 51, 48, 22], ⟨579, true, (122263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [76, 1, 51, 97, 82, 81], ⟨127, false, (134603/200000)⟩⟩]
def state29 : List Endpoint := [⟨127, false, (134603/200000)⟩, ⟨579, true, (122263/1000000)⟩, ⟨157, true, (7983/50000)⟩, ⟨267, true, (113681/1000000)⟩, ⟨79, true, (221103/1000000)⟩, ⟨57, true, (17659/100000)⟩, ⟨368, true, (7253/62500)⟩, ⟨16, true, (60857/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [76, 1, 97, 98, 34, 39], ⟨47, true, (83181/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [77, 2, 98, 99, 59, 60, 31], ⟨237, true, (97207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [78, 3, 99, 100, 31, 29], ⟨247, true, (13447/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [79, 4, 100, 101, 29, 57], ⟨347, true, (151923/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [80, 5, 101, 102, 29, 49], ⟨147, true, (13531/125000)⟩⟩, ⟨.polynomial 77, [17, 116, 46], ⟨24, true, (366267/1000000)⟩⟩, ⟨.polynomial 0, [118, 117, 22], ⟨34, true, (95577/250000)⟩⟩, ⟨.polynomial 41, [119, 14, 106], ⟨13, true, (153857/500000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (153857/500000)⟩, ⟨34, true, (95577/250000)⟩, ⟨24, true, (366267/1000000)⟩, ⟨147, true, (13531/125000)⟩, ⟨347, true, (151923/1000000)⟩, ⟨247, true, (13447/62500)⟩, ⟨237, true, (97207/500000)⟩, ⟨47, true, (83181/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (153857/500000)⟩, ⟨34, true, (95577/250000)⟩, ⟨24, true, (366267/1000000)⟩, ⟨147, true, (13531/125000)⟩, ⟨347, true, (151923/1000000)⟩, ⟨247, true, (13447/62500)⟩, ⟨237, true, (97207/500000)⟩, ⟨47, true, (83181/500000)⟩, ⟨127, false, (134603/200000)⟩, ⟨579, true, (122263/1000000)⟩, ⟨157, true, (7983/50000)⟩, ⟨267, true, (113681/1000000)⟩, ⟨79, true, (221103/1000000)⟩, ⟨57, true, (17659/100000)⟩, ⟨368, true, (7253/62500)⟩, ⟨16, true, (60857/500000)⟩, ⟨456, true, (89753/250000)⟩, ⟨236, true, (120101/1000000)⟩, ⟨356, false, (430757/1000000)⟩, ⟨69, true, (122111/1000000)⟩, ⟨689, true, (7613/50000)⟩, ⟨169, true, (2079/20000)⟩, ⟨679, true, (88129/500000)⟩, ⟨569, true, (227051/1000000)⟩, ⟨135, false, (16569/25000)⟩, ⟨134, false, (64051/100000)⟩, ⟨59, true, (32339/200000)⟩, ⟨248, true, (32399/200000)⟩, ⟨28, true, (89447/500000)⟩, ⟨249, true, (265211/500000)⟩, ⟨258, true, (353467/1000000)⟩, ⟨235, false, (163437/250000)⟩, ⟨48, true, (354013/1000000)⟩, ⟨257, true, (14927/100000)⟩, ⟨49, true, (328409/1000000)⟩, ⟨369, true, (50819/500000)⟩, ⟨168, true, (123647/1000000)⟩, ⟨149, true, (3329/25000)⟩, ⟨15, true, (13019/100000)⟩, ⟨359, true, (344321/1000000)⟩, ⟨234, true, (3111/25000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨139, false, (57117490267/100000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (720381867/2000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 30, 31, 35, 36, 39, 41, 45, 47, 48, 52, 53, 56, 58, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [7, 13, 67], ⟨45, true, (27247/62500)⟩⟩, ⟨.polynomial 44, [16, 79, 37], ⟨18, true, (338361/1000000)⟩⟩, ⟨.polynomial 78, [80, 21, 22], ⟨89, true, (367371/1000000)⟩⟩, ⟨.polynomial 45, [20, 77, 71], ⟨123, true, (306101/1000000)⟩⟩, ⟨.polynomial 46, [21, 77, 39], ⟨239, true, (314739/1000000)⟩⟩, ⟨.polynomial 47, [10, 38, 72], ⟨245, true, (228711/500000)⟩⟩, ⟨.polynomial 48, [81, 79, 29], ⟨259, true, (413051/1000000)⟩⟩, ⟨.polynomial 79, [18, 80, 29], ⟨279, true, (382939/1000000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (382939/1000000)⟩, ⟨259, true, (413051/1000000)⟩, ⟨245, true, (228711/500000)⟩, ⟨239, true, (314739/1000000)⟩, ⟨123, true, (306101/1000000)⟩, ⟨89, true, (367371/1000000)⟩, ⟨18, true, (338361/1000000)⟩, ⟨45, true, (27247/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [12, 77, 75], ⟨345, true, (337923/1000000)⟩⟩, ⟨.polynomial 50, [76, 12, 19], ⟨145, true, (90227/250000)⟩⟩, ⟨.polynomial 51, [77, 76, 19], ⟨459, true, (308263/1000000)⟩⟩, ⟨.polynomial 80, [13, 89, 39, 91, 69], ⟨26, true, (97383/1000000)⟩⟩, ⟨.polynomial 81, [92, 9, 46, 90, 70], ⟨69, true, (1942/15625)⟩⟩, ⟨.polynomial 52, [53, 83, 9, 4, 38], ⟨235, true, (257143/1000000)⟩⟩, ⟨.polynomial 4, [10, 85, 91, 86, 62], ⟨234, true, (124501/1000000)⟩⟩, ⟨.polynomial 82, [92, 54, 10, 56, 46], ⟨389, true, (145269/1000000)⟩⟩]
def state32 : List Endpoint := [⟨389, true, (145269/1000000)⟩, ⟨234, true, (124501/1000000)⟩, ⟨235, true, (257143/1000000)⟩, ⟨69, true, (1942/15625)⟩, ⟨26, true, (97383/1000000)⟩, ⟨459, true, (308263/1000000)⟩, ⟨145, true, (90227/250000)⟩, ⟨345, true, (337923/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 83, [86, 30, 57, 84, 34], ⟨138, true, (87907/500000)⟩⟩, ⟨.polynomial 84, [16, 83, 51, 84, 62], ⟨47, true, (3359/20000)⟩⟩, ⟨.polynomial 6, [12, 84, 47, 85, 63], ⟨247, true, (43411/200000)⟩⟩, ⟨.polynomial 85, [10, 56, 91, 8, 65], ⟨349, true, (179667/500000)⟩⟩, ⟨.polynomial 7, [11, 86, 0, 87, 65], ⟨347, true, (30641/200000)⟩⟩, ⟨.polynomial 86, [11, 87, 88, 58, 66], ⟨147, true, (108559/1000000)⟩⟩, ⟨.polynomial 8, [104, 89, 21, 91, 71], ⟨57, true, (22243/125000)⟩⟩, ⟨.polynomial 10, [93, 90, 92, 13, 72], ⟨157, true, (79963/500000)⟩⟩]
def state33 : List Endpoint := [⟨157, true, (79963/500000)⟩, ⟨57, true, (22243/125000)⟩, ⟨147, true, (108559/1000000)⟩, ⟨347, true, (30641/200000)⟩, ⟨349, true, (179667/500000)⟩, ⟨247, true, (43411/200000)⟩, ⟨47, true, (3359/20000)⟩, ⟨138, true, (87907/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 11, [15, 88, 94, 13, 70], ⟨359, true, (346699/1000000)⟩⟩, ⟨.polynomial 12, [94, 14, 0, 92, 74], ⟨579, true, (122763/1000000)⟩⟩, ⟨.polynomial 55, [26, 16, 64, 98, 50], ⟨14, true, (129941/500000)⟩⟩, ⟨.polynomial 13, [27, 91, 106, 97, 74], ⟨15, true, (130263/1000000)⟩⟩, ⟨.polynomial 13, [28, 92, 107, 98, 85], ⟨139, true, (63123/500000)⟩⟩, ⟨.polynomial 14, [27, 93, 108, 94, 86], ⟨189, true, (13779/125000)⟩⟩, ⟨.polynomial 56, [102, 94, 1, 20, 54], ⟨149, true, (33673/250000)⟩⟩, ⟨.polynomial 58, [99, 63, 45, 4, 14, 111, 92], ⟨168, true, (31883/250000)⟩⟩]
def state34 : List Endpoint := [⟨168, true, (31883/250000)⟩, ⟨149, true, (33673/250000)⟩, ⟨189, true, (13779/125000)⟩, ⟨139, true, (63123/500000)⟩, ⟨15, true, (130263/1000000)⟩, ⟨14, true, (129941/500000)⟩, ⟨579, true, (122763/1000000)⟩, ⟨359, true, (346699/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [23, 47, 22, 113, 102, 112, 57], ⟨56, true, (1881/10000)⟩⟩, ⟨.polynomial 61, [113, 63, 111, 27, 65, 108, 95], ⟨468, true, (44279/250000)⟩⟩, ⟨.polynomial 63, [25, 108, 24, 51, 106, 109, 58], ⟨246, true, (44691/250000)⟩⟩, ⟨.polynomial 87, [103, 27, 56, 41, 6, 46, 43], ⟨369, true, (26067/250000)⟩⟩, ⟨.polynomial 64, [35, 7, 25, 36, 62, 108, 60], ⟨49, true, (170411/500000)⟩⟩, ⟨.polynomial 65, [53, 8, 60, 109, 26, 105, 61], ⟨469, true, (272641/1000000)⟩⟩, ⟨.polynomial 24, [23, 14, 114, 107, 34, 105, 63], ⟨257, true, (150483/1000000)⟩⟩, ⟨.polynomial 25, [27, 119, 4], ⟨24, true, (369147/1000000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (369147/1000000)⟩, ⟨257, true, (150483/1000000)⟩, ⟨469, true, (272641/1000000)⟩, ⟨49, true, (170411/500000)⟩, ⟨369, true, (26067/250000)⟩, ⟨246, true, (44691/250000)⟩, ⟨468, true, (44279/250000)⟩, ⟨56, true, (1881/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨24, true, (369147/1000000)⟩, ⟨257, true, (150483/1000000)⟩, ⟨469, true, (272641/1000000)⟩, ⟨49, true, (170411/500000)⟩, ⟨369, true, (26067/250000)⟩, ⟨246, true, (44691/250000)⟩, ⟨468, true, (44279/250000)⟩, ⟨56, true, (1881/10000)⟩, ⟨168, true, (31883/250000)⟩, ⟨149, true, (33673/250000)⟩, ⟨189, true, (13779/125000)⟩, ⟨139, true, (63123/500000)⟩, ⟨15, true, (130263/1000000)⟩, ⟨579, true, (122763/1000000)⟩, ⟨359, true, (346699/1000000)⟩, ⟨157, true, (79963/500000)⟩, ⟨57, true, (22243/125000)⟩, ⟨147, true, (108559/1000000)⟩, ⟨347, true, (30641/200000)⟩, ⟨349, true, (179667/500000)⟩, ⟨247, true, (43411/200000)⟩, ⟨47, true, (3359/20000)⟩, ⟨138, true, (87907/500000)⟩, ⟨389, true, (145269/1000000)⟩, ⟨234, true, (124501/1000000)⟩, ⟨235, true, (257143/1000000)⟩, ⟨69, true, (1942/15625)⟩, ⟨26, true, (97383/1000000)⟩, ⟨279, true, (382939/1000000)⟩, ⟨259, true, (413051/1000000)⟩, ⟨123, true, (306101/1000000)⟩, ⟨13, true, (153857/500000)⟩, ⟨34, true, (95577/250000)⟩, ⟨79, true, (221103/1000000)⟩, ⟨16, true, (60857/500000)⟩, ⟨456, true, (89753/250000)⟩, ⟨236, true, (120101/1000000)⟩, ⟨689, true, (7613/50000)⟩, ⟨135, false, (16569/25000)⟩, ⟨248, true, (32399/200000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 36, 40, 41, 52, 55, 56, 57, 60, 64, 67, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [78, 26, 4], ⟨39, true, (80389/250000)⟩⟩, ⟨.polynomial 26, [22, 17, 65], ⟨45, true, (219447/500000)⟩⟩, ⟨.polynomial 27, [79, 77, 8], ⟨48, true, (90779/250000)⟩⟩, ⟨.polynomial 69, [78, 29, 40], ⟨89, true, (92387/250000)⟩⟩, ⟨.polynomial 71, [40, 74, 8], ⟨239, true, (317369/1000000)⟩⟩, ⟨.polynomial 28, [25, 6, 69], ⟨245, true, (230269/500000)⟩⟩, ⟨.polynomial 72, [0, 45, 49], ⟨258, true, (373533/1000000)⟩⟩, ⟨.polynomial 73, [12, 77, 9], ⟨249, true, (108881/200000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (108881/200000)⟩, ⟨258, true, (373533/1000000)⟩, ⟨245, true, (230269/500000)⟩, ⟨239, true, (317369/1000000)⟩, ⟨89, true, (92387/250000)⟩, ⟨48, true, (90779/250000)⟩, ⟨45, true, (219447/500000)⟩, ⟨39, true, (80389/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [26, 74, 72], ⟨345, true, (67841/200000)⟩⟩, ⟨.polynomial 88, [47, 23, 51], ⟨139, false, (565061/1000000)⟩⟩, ⟨.polynomial 31, [74, 27, 25], ⟨145, true, (72297/200000)⟩⟩, ⟨.polynomial 89, [46, 54, 17], ⟨568, true, (35891/125000)⟩⟩, ⟨.polynomial 32, [76, 75, 25], ⟨459, true, (308763/1000000)⟩⟩, ⟨.polynomial 75, [13, 69], ⟨28, true, (181281/1000000)⟩⟩, ⟨.polynomial 33, [11, 75], ⟨248, true, (166161/1000000)⟩⟩, ⟨.polynomial 34, [44, 75], ⟨59, true, (166083/1000000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (166083/1000000)⟩, ⟨248, true, (166161/1000000)⟩, ⟨28, true, (181281/1000000)⟩, ⟨459, true, (308763/1000000)⟩, ⟨568, true, (35891/125000)⟩, ⟨145, true, (72297/200000)⟩, ⟨139, false, (565061/1000000)⟩, ⟨345, true, (67841/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [5], ⟨134, false, (127703/200000)⟩⟩, ⟨.polynomial 37, [8], ⟨135, false, (132159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [79, 23, 95, 45, 2, 47, 5], ⟨569, true, (58129/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [80, 24, 96, 46, 52, 47, 82], ⟨679, true, (36573/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [80, 92, 27, 47, 52, 44, 11], ⟨346, true, (98941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 0, 98, 99, 33, 88, 10], ⟨156, true, (218849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [81, 1, 99, 100, 98, 33, 31], ⟨169, true, (104189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 88, 57, 101, 19, 46, 33], ⟨689, true, (2462/15625)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (2462/15625)⟩, ⟨169, true, (104189/1000000)⟩, ⟨156, true, (218849/1000000)⟩, ⟨346, true, (98941/500000)⟩, ⟨679, true, (36573/200000)⟩, ⟨569, true, (58129/250000)⟩, ⟨135, false, (132159/200000)⟩, ⟨134, false, (127703/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [80, 30, 99, 101, 24, 10], ⟨26, true, (24581/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [81, 31, 100, 102, 28, 21], ⟨69, true, (63447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [82, 32, 101, 103, 84, 17, 66], ⟨356, false, (215203/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 35, 102, 61, 108, 57, 101], ⟨236, true, (2403/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [81, 93, 99, 0, 22, 19, 17], ⟨456, true, (90627/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 33, 99, 1, 109, 60, 105], ⟨16, true, (60887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [81, 94, 31, 50, 59, 17], ⟨579, true, (12301/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [80, 9, 102, 103, 105, 71, 53], ⟨368, true, (116351/1000000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (116351/1000000)⟩, ⟨579, true, (12301/100000)⟩, ⟨16, true, (60887/500000)⟩, ⟨456, true, (90627/250000)⟩, ⟨236, true, (2403/20000)⟩, ⟨356, false, (215203/500000)⟩, ⟨69, true, (63447/500000)⟩, ⟨26, true, (24581/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨368, true, (116351/1000000)⟩, ⟨579, true, (12301/100000)⟩, ⟨16, true, (60887/500000)⟩, ⟨456, true, (90627/250000)⟩, ⟨236, true, (2403/20000)⟩, ⟨356, false, (215203/500000)⟩, ⟨69, true, (63447/500000)⟩, ⟨26, true, (24581/250000)⟩, ⟨689, true, (2462/15625)⟩, ⟨169, true, (104189/1000000)⟩, ⟨346, true, (98941/500000)⟩, ⟨679, true, (36573/200000)⟩, ⟨569, true, (58129/250000)⟩, ⟨135, false, (132159/200000)⟩, ⟨134, false, (127703/200000)⟩, ⟨59, true, (166083/1000000)⟩, ⟨248, true, (166161/1000000)⟩, ⟨28, true, (181281/1000000)⟩, ⟨568, true, (35891/125000)⟩, ⟨145, true, (72297/200000)⟩, ⟨139, false, (565061/1000000)⟩, ⟨345, true, (67841/200000)⟩, ⟨249, true, (108881/200000)⟩, ⟨258, true, (373533/1000000)⟩, ⟨245, true, (230269/500000)⟩, ⟨239, true, (317369/1000000)⟩, ⟨48, true, (90779/250000)⟩, ⟨45, true, (219447/500000)⟩, ⟨39, true, (80389/250000)⟩, ⟨257, true, (150483/1000000)⟩, ⟨49, true, (170411/500000)⟩, ⟨246, true, (44691/250000)⟩, ⟨149, true, (33673/250000)⟩, ⟨15, true, (130263/1000000)⟩, ⟨147, true, (108559/1000000)⟩, ⟨347, true, (30641/200000)⟩, ⟨349, true, (179667/500000)⟩, ⟨234, true, (124501/1000000)⟩, ⟨235, true, (257143/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨138, false, (144923879027/250000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (256704340529/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 37, 41, 44, 49, 50, 51, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [46, 63, 65, 35, 78, 27], ⟨57, true, (2789/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [47, 64, 66, 36, 29, 31, 16], ⟨79, true, (28497/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [48, 65, 67, 37, 6, 33, 73], ⟨267, true, (28541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 66, 68, 38, 69, 22], ⟨157, true, (80017/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [48, 0, 38, 67, 53, 52], ⟨127, false, (168197/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [48, 6, 67, 68, 32, 35], ⟨47, true, (42831/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [49, 7, 68, 69, 43, 44, 31], ⟨237, true, (24503/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [50, 8, 69, 70, 31, 29], ⟨247, true, (55203/250000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (55203/250000)⟩, ⟨237, true, (24503/125000)⟩, ⟨47, true, (42831/250000)⟩, ⟨127, false, (168197/250000)⟩, ⟨157, true, (80017/500000)⟩, ⟨267, true, (28541/250000)⟩, ⟨79, true, (28497/125000)⟩, ⟨57, true, (2789/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [51, 9, 70, 71, 29, 44], ⟨347, true, (153487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [52, 10, 71, 72, 28, 41], ⟨147, true, (109023/1000000)⟩⟩, ⟨.polynomial 77, [17, 86, 41], ⟨24, true, (46261/125000)⟩⟩, ⟨.polynomial 0, [88, 87, 21], ⟨34, true, (191941/500000)⟩⟩, ⟨.polynomial 41, [89, 14, 76], ⟨13, true, (153887/500000)⟩⟩, ⟨.polynomial 42, [7, 12, 76], ⟨45, true, (22141/50000)⟩⟩, ⟨.polynomial 78, [88, 20, 22], ⟨89, true, (188731/500000)⟩⟩, ⟨.polynomial 45, [19, 85, 79], ⟨123, true, (6123/20000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (6123/20000)⟩, ⟨89, true, (188731/500000)⟩, ⟨45, true, (22141/50000)⟩, ⟨13, true, (153887/500000)⟩, ⟨34, true, (191941/500000)⟩, ⟨24, true, (46261/125000)⟩, ⟨147, true, (109023/1000000)⟩, ⟨347, true, (153487/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [8, 45, 79], ⟨245, true, (92859/200000)⟩⟩, ⟨.polynomial 48, [88, 86, 29], ⟨259, true, (104629/250000)⟩⟩, ⟨.polynomial 79, [15, 87, 29], ⟨279, true, (390029/1000000)⟩⟩, ⟨.polynomial 49, [10, 84, 82], ⟨345, true, (339487/1000000)⟩⟩, ⟨.polynomial 50, [83, 10, 16], ⟨145, true, (362057/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 22], ⟨459, true, (30901/100000)⟩⟩, ⟨.polynomial 80, [11, 96, 39, 98, 77], ⟨26, true, (24623/250000)⟩⟩, ⟨.polynomial 81, [99, 8, 53, 97, 78], ⟨69, true, (32077/250000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (32077/250000)⟩, ⟨26, true, (24623/250000)⟩, ⟨459, true, (30901/100000)⟩, ⟨145, true, (362057/1000000)⟩, ⟨345, true, (339487/1000000)⟩, ⟨279, true, (390029/1000000)⟩, ⟨259, true, (104629/250000)⟩, ⟨245, true, (92859/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [61, 90, 8, 4, 38], ⟨235, true, (25877/100000)⟩⟩, ⟨.polynomial 4, [9, 92, 98, 93, 70], ⟨234, true, (124509/1000000)⟩⟩, ⟨.polynomial 83, [92, 26, 65, 90, 31], ⟨138, true, (11019/62500)⟩⟩, ⟨.polynomial 6, [10, 89, 49, 90, 70], ⟨247, true, (221637/1000000)⟩⟩, ⟨.polynomial 85, [8, 60, 96, 6, 72], ⟨349, true, (361377/1000000)⟩⟩, ⟨.polynomial 7, [9, 91, 0, 92, 72], ⟨347, true, (76999/500000)⟩⟩, ⟨.polynomial 86, [9, 92, 93, 62, 73], ⟨147, true, (27287/250000)⟩⟩, ⟨.polynomial 90, [60, 9, 13, 94, 81], ⟨579, true, (123801/1000000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (123801/1000000)⟩, ⟨147, true, (27287/250000)⟩, ⟨347, true, (76999/500000)⟩, ⟨349, true, (361377/1000000)⟩, ⟨247, true, (221637/1000000)⟩, ⟨138, true, (11019/62500)⟩, ⟨234, true, (124509/1000000)⟩, ⟨235, true, (25877/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (123801/1000000)⟩, ⟨147, true, (27287/250000)⟩, ⟨347, true, (76999/500000)⟩, ⟨349, true, (361377/1000000)⟩, ⟨247, true, (221637/1000000)⟩, ⟨138, true, (11019/62500)⟩, ⟨234, true, (124509/1000000)⟩, ⟨235, true, (25877/100000)⟩, ⟨69, true, (32077/250000)⟩, ⟨26, true, (24623/250000)⟩, ⟨459, true, (30901/100000)⟩, ⟨145, true, (362057/1000000)⟩, ⟨345, true, (339487/1000000)⟩, ⟨279, true, (390029/1000000)⟩, ⟨259, true, (104629/250000)⟩, ⟨245, true, (92859/200000)⟩, ⟨123, true, (6123/20000)⟩, ⟨45, true, (22141/50000)⟩, ⟨13, true, (153887/500000)⟩, ⟨34, true, (191941/500000)⟩, ⟨237, true, (24503/125000)⟩, ⟨127, false, (168197/250000)⟩, ⟨267, true, (28541/250000)⟩, ⟨79, true, (28497/125000)⟩, ⟨368, true, (116351/1000000)⟩, ⟨16, true, (60887/500000)⟩, ⟨456, true, (90627/250000)⟩, ⟨236, true, (2403/20000)⟩, ⟨689, true, (2462/15625)⟩, ⟨169, true, (104189/1000000)⟩, ⟨569, true, (58129/250000)⟩, ⟨135, false, (132159/200000)⟩, ⟨134, false, (127703/200000)⟩, ⟨59, true, (166083/1000000)⟩, ⟨248, true, (166161/1000000)⟩, ⟨568, true, (35891/125000)⟩, ⟨139, false, (565061/1000000)⟩, ⟨258, true, (373533/1000000)⟩, ⟨48, true, (90779/250000)⟩, ⟨15, true, (130263/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 25, 27, 29, 30, 32, 34, 35, 36, 40, 41, 44, 45, 46, 47, 48, 50, 52, 55, 58, 65, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [66, 63, 65, 11, 46], ⟨157, true, (80071/500000)⟩⟩, ⟨.polynomial 11, [13, 62, 67, 11, 46], ⟨359, true, (347671/1000000)⟩⟩, ⟨.polynomial 55, [20, 13, 41, 70, 33], ⟨14, true, (10451/40000)⟩⟩, ⟨.polynomial 13, [21, 64, 78, 69, 39], ⟨15, true, (131683/1000000)⟩⟩, ⟨.polynomial 13, [22, 65, 79, 70, 58], ⟨139, true, (7891/62500)⟩⟩, ⟨.polynomial 56, [73, 66, 0, 16, 36], ⟨149, true, (67659/500000)⟩⟩, ⟨.polynomial 58, [70, 44, 30, 3, 11, 82, 64], ⟨168, true, (129351/1000000)⟩⟩, ⟨.polynomial 59, [19, 32, 18, 84, 73, 83, 39], ⟨56, true, (37837/200000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (37837/200000)⟩, ⟨168, true, (129351/1000000)⟩, ⟨149, true, (67659/500000)⟩, ⟨139, true, (7891/62500)⟩, ⟨15, true, (131683/1000000)⟩, ⟨14, true, (10451/40000)⟩, ⟨359, true, (347671/1000000)⟩, ⟨157, true, (80071/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [84, 45, 82, 23, 46, 79, 67], ⟨468, true, (45649/250000)⟩⟩, ⟨.polynomial 63, [21, 79, 20, 36, 77, 80, 40], ⟨246, true, (22469/125000)⟩⟩, ⟨.polynomial 87, [74, 23, 39, 30, 5, 32, 31], ⟨369, true, (52847/500000)⟩⟩, ⟨.polynomial 64, [28, 6, 21, 29, 44, 79, 42], ⟨49, true, (346651/1000000)⟩⟩, ⟨.polynomial 65, [38, 7, 42, 80, 22, 76, 43], ⟨469, true, (278117/1000000)⟩⟩, ⟨.polynomial 24, [19, 12, 85, 78, 29, 76, 45], ⟨257, true, (30201/200000)⟩⟩, ⟨.polynomial 25, [23, 90, 4], ⟨24, true, (92811/250000)⟩⟩, ⟨.polynomial 27, [91, 89, 6], ⟨48, true, (92149/250000)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (92149/250000)⟩, ⟨24, true, (92811/250000)⟩, ⟨257, true, (30201/200000)⟩, ⟨469, true, (278117/1000000)⟩, ⟨49, true, (346651/1000000)⟩, ⟨369, true, (52847/500000)⟩, ⟨246, true, (22469/125000)⟩, ⟨468, true, (45649/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 91, [8, 90, 51], ⟨58, true, (569313/1000000)⟩⟩, ⟨.polynomial 69, [91, 25, 45], ⟨89, true, (94719/250000)⟩⟩, ⟨.polynomial 71, [45, 87, 7], ⟨239, true, (79711/250000)⟩⟩, ⟨.polynomial 28, [23, 5, 82], ⟨245, true, (232821/500000)⟩⟩, ⟨.polynomial 72, [0, 54, 63], ⟨258, true, (382803/1000000)⟩⟩, ⟨.polynomial 73, [11, 90, 8], ⟨249, true, (550869/1000000)⟩⟩, ⟨.polynomial 30, [24, 87, 85], ⟨345, true, (169999/500000)⟩⟩, ⟨.polynomial 88, [54, 21, 65], ⟨139, false, (140531/250000)⟩⟩]
def state46 : List Endpoint := [⟨139, false, (140531/250000)⟩, ⟨345, true, (169999/500000)⟩, ⟨249, true, (550869/1000000)⟩, ⟨258, true, (382803/1000000)⟩, ⟨245, true, (232821/500000)⟩, ⟨239, true, (79711/250000)⟩, ⟨89, true, (94719/250000)⟩, ⟨58, true, (569313/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [87, 25, 23], ⟨145, true, (36229/100000)⟩⟩, ⟨.polynomial 32, [88, 87, 25], ⟨459, true, (309801/1000000)⟩⟩, ⟨.polynomial 75, [11, 81], ⟨28, true, (182311/1000000)⟩⟩, ⟨.polynomial 33, [11, 87], ⟨248, true, (42167/250000)⟩⟩, ⟨.polynomial 34, [42, 87], ⟨59, true, (4207/25000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (63771/100000)⟩⟩, ⟨.polynomial 37, [7], ⟨135, false, (330001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [91, 21, 107, 40, 2, 45, 5], ⟨569, true, (235341/1000000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (235341/1000000)⟩, ⟨135, false, (330001/500000)⟩, ⟨134, false, (63771/100000)⟩, ⟨59, true, (4207/25000)⟩, ⟨248, true, (42167/250000)⟩, ⟨28, true, (182311/1000000)⟩, ⟨459, true, (309801/1000000)⟩, ⟨145, true, (36229/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [92, 22, 108, 41, 55, 45, 94], ⟨679, true, (46627/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [92, 104, 25, 42, 52, 39, 10], ⟨346, true, (198643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [92, 0, 110, 111, 30, 100, 9], ⟨156, true, (43993/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [93, 1, 111, 112, 110, 30, 29], ⟨169, true, (26071/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [91, 27, 110, 112, 21, 9], ⟨26, true, (49441/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [92, 28, 111, 113, 25, 19], ⟨69, true, (64801/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [93, 29, 112, 114, 95, 15, 78], ⟨356, false, (53783/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [92, 32, 113, 64, 118, 55, 112], ⟨236, true, (30039/250000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (30039/250000)⟩, ⟨356, false, (53783/125000)⟩, ⟨69, true, (64801/500000)⟩, ⟨26, true, (49441/500000)⟩, ⟨169, true, (26071/250000)⟩, ⟨156, true, (43993/200000)⟩, ⟨346, true, (198643/1000000)⟩, ⟨679, true, (46627/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨236, true, (30039/250000)⟩, ⟨356, false, (53783/125000)⟩, ⟨69, true, (64801/500000)⟩, ⟨26, true, (49441/500000)⟩, ⟨169, true, (26071/250000)⟩, ⟨156, true, (43993/200000)⟩, ⟨346, true, (198643/1000000)⟩, ⟨679, true, (46627/250000)⟩, ⟨569, true, (235341/1000000)⟩, ⟨135, false, (330001/500000)⟩, ⟨134, false, (63771/100000)⟩, ⟨248, true, (42167/250000)⟩, ⟨28, true, (182311/1000000)⟩, ⟨459, true, (309801/1000000)⟩, ⟨145, true, (36229/100000)⟩, ⟨139, false, (140531/250000)⟩, ⟨345, true, (169999/500000)⟩, ⟨249, true, (550869/1000000)⟩, ⟨258, true, (382803/1000000)⟩, ⟨245, true, (232821/500000)⟩, ⟨239, true, (79711/250000)⟩, ⟨89, true, (94719/250000)⟩, ⟨58, true, (569313/1000000)⟩, ⟨48, true, (92149/250000)⟩, ⟨257, true, (30201/200000)⟩, ⟨369, true, (52847/500000)⟩, ⟨246, true, (22469/125000)⟩, ⟨56, true, (37837/200000)⟩, ⟨149, true, (67659/500000)⟩, ⟨15, true, (131683/1000000)⟩, ⟨14, true, (10451/40000)⟩, ⟨147, true, (27287/250000)⟩, ⟨347, true, (76999/500000)⟩, ⟨349, true, (361377/1000000)⟩, ⟨247, true, (221637/1000000)⟩, ⟨138, true, (11019/62500)⟩, ⟨234, true, (124509/1000000)⟩, ⟨235, true, (25877/100000)⟩, ⟨259, true, (104629/250000)⟩, ⟨13, true, (153887/500000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨124, false, (418304496931/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 32, 34, 36, 37, 41, 42, 43, 44, 45, 46, 47, 54, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 64, 70, 0, 19, 16, 14], ⟨456, true, (363973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 26, 70, 1, 79, 40, 76], ⟨16, true, (60891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [52, 65, 26, 36, 40, 15], ⟨579, true, (124207/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [51, 8, 73, 74, 76, 43, 38], ⟨368, true, (29103/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [50, 67, 69, 36, 43, 34, 33], ⟨17, true, (188979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 68, 70, 37, 5, 31, 76], ⟨267, true, (2287/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [52, 69, 71, 38, 72, 20], ⟨157, true, (32037/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [52, 0, 38, 70, 56, 55], ⟨127, false, (336349/500000)⟩⟩]
def state49 : List Endpoint := [⟨127, false, (336349/500000)⟩, ⟨157, true, (32037/200000)⟩, ⟨267, true, (2287/20000)⟩, ⟨17, true, (188979/1000000)⟩, ⟨368, true, (29103/250000)⟩, ⟨579, true, (124207/1000000)⟩, ⟨16, true, (60891/500000)⟩, ⟨456, true, (363973/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [52, 5, 70, 71, 84, 35, 10], ⟨67, true, (1909/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [53, 6, 71, 72, 32, 31, 30], ⟨78, true, (414957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [54, 7, 72, 73, 46, 47, 30], ⟨237, true, (19671/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [55, 8, 73, 74, 30, 28], ⟨247, true, (111677/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [56, 9, 74, 75, 28, 45], ⟨347, true, (15411/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [57, 10, 75, 76, 27, 41], ⟨147, true, (109337/1000000)⟩⟩, ⟨.polynomial 77, [17, 90, 40], ⟨24, true, (185817/500000)⟩⟩, ⟨.polynomial 0, [92, 91, 21], ⟨34, true, (384643/1000000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (384643/1000000)⟩, ⟨24, true, (185817/500000)⟩, ⟨147, true, (109337/1000000)⟩, ⟨347, true, (15411/100000)⟩, ⟨247, true, (111677/500000)⟩, ⟨237, true, (19671/100000)⟩, ⟨78, true, (414957/1000000)⟩, ⟨67, true, (1909/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [93, 14, 80], ⟨13, true, (153891/500000)⟩⟩, ⟨.polynomial 45, [17, 87, 81], ⟨123, true, (76539/250000)⟩⟩, ⟨.polynomial 47, [6, 42, 81], ⟨245, true, (467359/1000000)⟩⟩, ⟨.polynomial 48, [90, 88, 27], ⟨259, true, (421341/1000000)⟩⟩, ⟨.polynomial 79, [14, 89, 27], ⟨279, true, (196929/500000)⟩⟩, ⟨.polynomial 49, [8, 86, 84], ⟨345, true, (34011/100000)⟩⟩, ⟨.polynomial 50, [85, 8, 15], ⟨145, true, (181261/500000)⟩⟩, ⟨.polynomial 51, [86, 85, 20], ⟨459, true, (310207/1000000)⟩⟩]
def state51 : List Endpoint := [⟨459, true, (310207/1000000)⟩, ⟨145, true, (181261/500000)⟩, ⟨345, true, (34011/100000)⟩, ⟨279, true, (196929/500000)⟩, ⟨259, true, (421341/1000000)⟩, ⟨245, true, (467359/1000000)⟩, ⟨123, true, (76539/250000)⟩, ⟨13, true, (153891/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨459, true, (310207/1000000)⟩, ⟨145, true, (181261/500000)⟩, ⟨345, true, (34011/100000)⟩, ⟨279, true, (196929/500000)⟩, ⟨259, true, (421341/1000000)⟩, ⟨245, true, (467359/1000000)⟩, ⟨123, true, (76539/250000)⟩, ⟨13, true, (153891/500000)⟩, ⟨34, true, (384643/1000000)⟩, ⟨24, true, (185817/500000)⟩, ⟨237, true, (19671/100000)⟩, ⟨78, true, (414957/1000000)⟩, ⟨67, true, (1909/15625)⟩, ⟨127, false, (336349/500000)⟩, ⟨267, true, (2287/20000)⟩, ⟨17, true, (188979/1000000)⟩, ⟨368, true, (29103/250000)⟩, ⟨16, true, (60891/500000)⟩, ⟨456, true, (363973/1000000)⟩, ⟨236, true, (30039/250000)⟩, ⟨356, false, (53783/125000)⟩, ⟨169, true, (26071/250000)⟩, ⟨569, true, (235341/1000000)⟩, ⟨135, false, (330001/500000)⟩, ⟨134, false, (63771/100000)⟩, ⟨248, true, (42167/250000)⟩, ⟨28, true, (182311/1000000)⟩, ⟨139, false, (140531/250000)⟩, ⟨249, true, (550869/1000000)⟩, ⟨258, true, (382803/1000000)⟩, ⟨48, true, (92149/250000)⟩, ⟨257, true, (30201/200000)⟩, ⟨149, true, (67659/500000)⟩, ⟨358, true, (1/5)⟩, ⟨37, false, (314519/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨15, false, (294674455551/500000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 28, 32, 33, 34, 35, 36, 39, 41, 42, 47, 48, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [9, 66, 26, 68, 47], ⟨26, true, (12369/125000)⟩⟩, ⟨.polynomial 92, [7, 26, 66, 65, 41], ⟨234, true, (12513/100000)⟩⟩, ⟨.polynomial 83, [60, 18, 35, 58, 22], ⟨138, true, (176431/1000000)⟩⟩, ⟨.polynomial 6, [8, 57, 31, 58, 40], ⟨247, true, (223731/1000000)⟩⟩, ⟨.polynomial 85, [6, 36, 64, 4, 42], ⟨349, true, (363003/1000000)⟩⟩, ⟨.polynomial 7, [7, 59, 0, 60, 42], ⟨347, true, (38623/250000)⟩⟩, ⟨.polynomial 86, [7, 60, 61, 38, 43], ⟨147, true, (27347/250000)⟩⟩, ⟨.polynomial 90, [38, 7, 11, 62, 49], ⟨579, true, (124677/1000000)⟩⟩]
def state52 : List Endpoint := [⟨579, true, (124677/1000000)⟩, ⟨147, true, (27347/250000)⟩, ⟨347, true, (38623/250000)⟩, ⟨349, true, (363003/1000000)⟩, ⟨247, true, (223731/1000000)⟩, ⟨138, true, (176431/1000000)⟩, ⟨234, true, (12513/100000)⟩, ⟨26, true, (12369/125000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 10, [66, 63, 65, 9, 47], ⟨157, true, (160229/1000000)⟩⟩, ⟨.polynomial 11, [11, 62, 67, 9, 47], ⟨359, true, (10903/31250)⟩⟩, ⟨.polynomial 13, [17, 63, 77, 68, 37], ⟨15, true, (33093/250000)⟩⟩, ⟨.polynomial 13, [18, 64, 78, 69, 57], ⟨139, true, (126257/1000000)⟩⟩, ⟨.polynomial 56, [72, 65, 0, 13, 35], ⟨149, true, (13557/100000)⟩⟩, ⟨.polynomial 59, [15, 30, 14, 82, 71, 81, 37], ⟨56, true, (37923/200000)⟩⟩, ⟨.polynomial 93, [70, 25, 30, 29, 11, 26, 48], ⟨168, true, (130589/1000000)⟩⟩, ⟨.polynomial 61, [83, 44, 81, 20, 45, 78, 66], ⟨468, true, (37061/200000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (37061/200000)⟩, ⟨168, true, (130589/1000000)⟩, ⟨56, true, (37923/200000)⟩, ⟨149, true, (13557/100000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨15, true, (33093/250000)⟩, ⟨359, true, (10903/31250)⟩, ⟨157, true, (160229/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [18, 78, 17, 35, 76, 79, 39], ⟨246, true, (180143/1000000)⟩⟩, ⟨.polynomial 87, [73, 20, 38, 27, 5, 31, 30], ⟨369, true, (106407/1000000)⟩⟩, ⟨.polynomial 65, [36, 6, 40, 78, 18, 74, 41], ⟨469, true, (17557/62500)⟩⟩, ⟨.polynomial 24, [17, 10, 83, 76, 25, 74, 43], ⟨257, true, (151369/1000000)⟩⟩, ⟨.polynomial 25, [19, 88, 3], ⟨24, true, (74419/200000)⟩⟩, ⟨.polynomial 27, [89, 87, 5], ⟨48, true, (74261/200000)⟩⟩, ⟨.polynomial 28, [18, 2, 77], ⟨245, true, (4681/10000)⟩⟩, ⟨.polynomial 72, [0, 48, 59], ⟨258, true, (48471/125000)⟩⟩]
def state54 : List Endpoint := [⟨258, true, (48471/125000)⟩, ⟨245, true, (4681/10000)⟩, ⟨48, true, (74261/200000)⟩, ⟨24, true, (74419/200000)⟩, ⟨257, true, (151369/1000000)⟩, ⟨469, true, (17557/62500)⟩, ⟨369, true, (106407/1000000)⟩, ⟨246, true, (180143/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 73, [7, 85, 5], ⟨249, true, (110811/200000)⟩⟩, ⟨.polynomial 30, [19, 82, 80], ⟨345, true, (85123/250000)⟩⟩, ⟨.polynomial 88, [49, 16, 61], ⟨139, false, (280053/500000)⟩⟩, ⟨.polynomial 31, [82, 20, 18], ⟨145, true, (362617/1000000)⟩⟩, ⟨.polynomial 32, [83, 82, 20], ⟨459, true, (310677/1000000)⟩⟩, ⟨.polynomial 75, [8, 76], ⟨28, true, (182729/1000000)⟩⟩, ⟨.polynomial 33, [8, 82], ⟨248, true, (42477/250000)⟩⟩, ⟨.polynomial 34, [35, 82], ⟨59, true, (21177/125000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (21177/125000)⟩, ⟨248, true, (42477/250000)⟩, ⟨28, true, (182729/1000000)⟩, ⟨459, true, (310677/1000000)⟩, ⟨145, true, (362617/1000000)⟩, ⟨139, false, (280053/500000)⟩, ⟨345, true, (85123/250000)⟩, ⟨249, true, (110811/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨59, true, (21177/125000)⟩, ⟨248, true, (42477/250000)⟩, ⟨28, true, (182729/1000000)⟩, ⟨459, true, (310677/1000000)⟩, ⟨145, true, (362617/1000000)⟩, ⟨139, false, (280053/500000)⟩, ⟨345, true, (85123/250000)⟩, ⟨249, true, (110811/200000)⟩, ⟨258, true, (48471/125000)⟩, ⟨245, true, (4681/10000)⟩, ⟨48, true, (74261/200000)⟩, ⟨24, true, (74419/200000)⟩, ⟨257, true, (151369/1000000)⟩, ⟨369, true, (106407/1000000)⟩, ⟨246, true, (180143/1000000)⟩, ⟨468, true, (37061/200000)⟩, ⟨168, true, (130589/1000000)⟩, ⟨56, true, (37923/200000)⟩, ⟨149, true, (13557/100000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨15, true, (33093/250000)⟩, ⟨347, true, (38623/250000)⟩, ⟨349, true, (363003/1000000)⟩, ⟨247, true, (223731/1000000)⟩, ⟨138, true, (176431/1000000)⟩, ⟨234, true, (12513/100000)⟩, ⟨26, true, (12369/125000)⟩, ⟨259, true, (421341/1000000)⟩, ⟨123, true, (76539/250000)⟩, ⟨13, true, (153891/500000)⟩, ⟨34, true, (384643/1000000)⟩, ⟨16, true, (60891/500000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (346981/500000)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨18, false, (364973/500000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30, 31, 36, 38, 39, 40, 49, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [4], ⟨134, false, (637383/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨135, false, (164877/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 16, 67, 28, 2, 29, 5], ⟨569, true, (236831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [51, 63, 20, 29, 33, 28, 9], ⟨346, true, (199427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 0, 69, 70, 24, 59, 8], ⟨156, true, (220497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [49, 20, 68, 70, 16, 7], ⟨26, true, (99109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [50, 21, 69, 71, 52, 12, 38], ⟨356, false, (13443/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 23, 70, 38, 75, 35, 69], ⟨236, true, (120157/1000000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (120157/1000000)⟩, ⟨356, false, (13443/31250)⟩, ⟨26, true, (99109/1000000)⟩, ⟨156, true, (220497/1000000)⟩, ⟨346, true, (199427/1000000)⟩, ⟨569, true, (236831/1000000)⟩, ⟨135, false, (164877/250000)⟩, ⟨134, false, (637383/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 61, 67, 0, 17, 14, 12], ⟨456, true, (364739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 22, 67, 1, 76, 38, 73], ⟨16, true, (121783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [50, 62, 22, 33, 37, 13], ⟨579, true, (7809/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [50, 6, 70, 71, 73, 43, 35], ⟨368, true, (116427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 64, 66, 33, 67, 16], ⟨157, true, (160247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [48, 2, 64, 65, 22, 20], ⟨247, true, (112297/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [49, 3, 65, 66, 20, 36], ⟨347, true, (9661/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [50, 4, 66, 67, 19, 33], ⟨147, true, (13683/125000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (13683/125000)⟩, ⟨347, true, (9661/62500)⟩, ⟨247, true, (112297/500000)⟩, ⟨157, true, (160247/1000000)⟩, ⟨368, true, (116427/1000000)⟩, ⟨579, true, (7809/62500)⟩, ⟨16, true, (121783/1000000)⟩, ⟨456, true, (364739/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 77, [10, 81, 30], ⟨24, true, (93063/250000)⟩⟩, ⟨.polynomial 0, [83, 82, 13], ⟨34, true, (385427/1000000)⟩⟩, ⟨.polynomial 41, [84, 8, 71], ⟨13, true, (307783/1000000)⟩⟩, ⟨.polynomial 45, [11, 78, 72], ⟨123, true, (306157/1000000)⟩⟩, ⟨.polynomial 47, [6, 32, 72], ⟨245, true, (468963/1000000)⟩⟩, ⟨.polynomial 48, [81, 79, 18], ⟨259, true, (422831/1000000)⟩⟩, ⟨.polynomial 49, [7, 76, 74], ⟨345, true, (10643/31250)⟩⟩, ⟨.polynomial 50, [75, 7, 10], ⟨145, true, (362711/1000000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (362711/1000000)⟩, ⟨345, true, (10643/31250)⟩, ⟨259, true, (422831/1000000)⟩, ⟨245, true, (468963/1000000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨34, true, (385427/1000000)⟩, ⟨24, true, (93063/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨145, true, (362711/1000000)⟩, ⟨345, true, (10643/31250)⟩, ⟨259, true, (422831/1000000)⟩, ⟨245, true, (468963/1000000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨34, true, (385427/1000000)⟩, ⟨24, true, (93063/250000)⟩, ⟨368, true, (116427/1000000)⟩, ⟨579, true, (7809/62500)⟩, ⟨16, true, (121783/1000000)⟩, ⟨456, true, (364739/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨356, false, (13443/31250)⟩, ⟨569, true, (236831/1000000)⟩, ⟨135, false, (164877/250000)⟩, ⟨134, false, (637383/1000000)⟩, ⟨248, true, (42477/250000)⟩, ⟨28, true, (182729/1000000)⟩, ⟨139, false, (280053/500000)⟩, ⟨249, true, (110811/200000)⟩, ⟨258, true, (48471/125000)⟩, ⟨48, true, (74261/200000)⟩, ⟨257, true, (151369/1000000)⟩, ⟨149, true, (13557/100000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 21, 22, 23, 25, 26, 29, 31, 32, 34, 36, 42, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [44, 43, 9], ⟨459, true, (9717/31250)⟩⟩, ⟨.polynomial 80, [8, 56, 19, 58, 37], ⟨26, true, (99137/1000000)⟩⟩, ⟨.polynomial 92, [6, 19, 56, 55, 34], ⟨234, true, (125607/1000000)⟩⟩, ⟨.polynomial 83, [50, 11, 29, 48, 16], ⟨138, true, (35297/200000)⟩⟩, ⟨.polynomial 6, [7, 47, 24, 48, 33], ⟨247, true, (224783/1000000)⟩⟩, ⟨.polynomial 85, [6, 29, 54, 4, 35], ⟨349, true, (18197/50000)⟩⟩, ⟨.polynomial 7, [7, 49, 0, 50, 35], ⟨347, true, (387/2500)⟩⟩, ⟨.polynomial 86, [7, 50, 51, 31, 36], ⟨147, true, (21897/200000)⟩⟩]
def state59 : List Endpoint := [⟨147, true, (21897/200000)⟩, ⟨347, true, (387/2500)⟩, ⟨349, true, (18197/50000)⟩, ⟨247, true, (224783/1000000)⟩, ⟨138, true, (35297/200000)⟩, ⟨234, true, (125607/1000000)⟩, ⟨26, true, (99137/1000000)⟩, ⟨459, true, (9717/31250)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 90, [31, 7, 10, 52, 42], ⟨579, true, (125203/1000000)⟩⟩, ⟨.polynomial 10, [56, 53, 55, 9, 40], ⟨157, true, (20033/125000)⟩⟩, ⟨.polynomial 11, [11, 52, 57, 9, 40], ⟨359, true, (10927/31250)⟩⟩, ⟨.polynomial 13, [16, 53, 67, 58, 30], ⟨15, true, (132849/1000000)⟩⟩, ⟨.polynomial 56, [61, 54, 37, 12, 27], ⟨149, true, (33927/250000)⟩⟩, ⟨.polynomial 59, [14, 23, 13, 71, 60, 70, 29], ⟨56, true, (18983/100000)⟩⟩, ⟨.polynomial 61, [71, 35, 69, 17, 36, 66, 54], ⟨468, true, (37343/200000)⟩⟩, ⟨.polynomial 63, [16, 66, 15, 27, 64, 67, 30], ⟨246, true, (180379/1000000)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (180379/1000000)⟩, ⟨468, true, (37343/200000)⟩, ⟨56, true, (18983/100000)⟩, ⟨149, true, (33927/250000)⟩, ⟨15, true, (132849/1000000)⟩, ⟨359, true, (10927/31250)⟩, ⟨157, true, (20033/125000)⟩, ⟨579, true, (125203/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 65, [27, 41, 30, 65, 15, 61, 31], ⟨469, true, (56487/200000)⟩⟩, ⟨.polynomial 24, [14, 7, 70, 63, 21, 61, 33], ⟨257, true, (75787/500000)⟩⟩, ⟨.polynomial 25, [16, 75, 2], ⟨24, true, (93129/250000)⟩⟩, ⟨.polynomial 27, [76, 74, 4], ⟨48, true, (74543/200000)⟩⟩, ⟨.polynomial 28, [15, 2, 64], ⟨245, true, (469357/1000000)⟩⟩, ⟨.polynomial 72, [0, 38, 49], ⟨258, true, (78053/200000)⟩⟩, ⟨.polynomial 73, [6, 72, 5], ⟨249, true, (277907/500000)⟩⟩, ⟨.polynomial 30, [16, 69, 67], ⟨345, true, (213/625)⟩⟩]
def state61 : List Endpoint := [⟨345, true, (213/625)⟩, ⟨249, true, (277907/500000)⟩, ⟨258, true, (78053/200000)⟩, ⟨245, true, (469357/1000000)⟩, ⟨48, true, (74543/200000)⟩, ⟨24, true, (93129/250000)⟩, ⟨257, true, (75787/500000)⟩, ⟨469, true, (56487/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 88, [39, 13, 51], ⟨139, false, (139711/250000)⟩⟩, ⟨.polynomial 31, [69, 17, 15], ⟨145, true, (362749/1000000)⟩⟩, ⟨.polynomial 32, [70, 69, 17], ⟨459, true, (311203/1000000)⟩⟩, ⟨.polynomial 75, [8, 63], ⟨28, true, (36587/200000)⟩⟩, ⟨.polynomial 33, [8, 69], ⟨248, true, (170553/1000000)⟩⟩, ⟨.polynomial 34, [31, 69], ⟨59, true, (34003/200000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (637251/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨135, false, (412/625)⟩⟩]
def state62 : List Endpoint := [⟨135, false, (412/625)⟩, ⟨134, false, (637251/1000000)⟩, ⟨59, true, (34003/200000)⟩, ⟨248, true, (170553/1000000)⟩, ⟨28, true, (36587/200000)⟩, ⟨459, true, (311203/1000000)⟩, ⟨145, true, (362749/1000000)⟩, ⟨139, false, (139711/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [73, 16, 89, 30, 2, 34, 5], ⟨569, true, (237613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [73, 85, 19, 31, 39, 30, 9], ⟨346, true, (199989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 0, 91, 92, 22, 81, 8], ⟨156, true, (220851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [71, 20, 90, 92, 16, 7], ⟨26, true, (99221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [72, 21, 91, 93, 74, 12, 62], ⟨356, false, (430121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 82, 88, 49, 16, 13, 11], ⟨456, true, (365159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [72, 82, 20, 33, 40, 11], ⟨579, true, (15669/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [72, 4, 90, 91, 93, 65, 35], ⟨368, true, (58217/500000)⟩⟩]
def state63 : List Endpoint := [⟨368, true, (58217/500000)⟩, ⟨579, true, (15669/125000)⟩, ⟨456, true, (365159/1000000)⟩, ⟨356, false, (430121/1000000)⟩, ⟨26, true, (99221/1000000)⟩, ⟨156, true, (220851/1000000)⟩, ⟨346, true, (199989/1000000)⟩, ⟨569, true, (237613/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨368, true, (58217/500000)⟩, ⟨579, true, (15669/125000)⟩, ⟨456, true, (365159/1000000)⟩, ⟨356, false, (430121/1000000)⟩, ⟨26, true, (99221/1000000)⟩, ⟨346, true, (199989/1000000)⟩, ⟨569, true, (237613/1000000)⟩, ⟨135, false, (412/625)⟩, ⟨134, false, (637251/1000000)⟩, ⟨248, true, (170553/1000000)⟩, ⟨28, true, (36587/200000)⟩, ⟨145, true, (362749/1000000)⟩, ⟨139, false, (139711/250000)⟩, ⟨345, true, (213/625)⟩, ⟨249, true, (277907/500000)⟩, ⟨258, true, (78053/200000)⟩, ⟨245, true, (469357/1000000)⟩, ⟨48, true, (74543/200000)⟩, ⟨257, true, (75787/500000)⟩, ⟨246, true, (180379/1000000)⟩, ⟨149, true, (33927/250000)⟩, ⟨347, true, (387/2500)⟩, ⟨349, true, (18197/50000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨16, true, (121783/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 33, 34, 44, 45, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [33, 46, 48, 21, 49, 11], ⟨157, true, (160271/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [32, 2, 46, 47, 17, 15], ⟨247, true, (28157/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [33, 3, 47, 48, 15, 24], ⟨347, true, (154849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [34, 4, 48, 49, 14, 23], ⟨147, true, (27381/250000)⟩⟩, ⟨.polynomial 77, [8, 63, 23], ⟨24, true, (1863/5000)⟩⟩, ⟨.polynomial 0, [65, 64, 10], ⟨34, true, (385989/1000000)⟩⟩, ⟨.polynomial 47, [4, 24, 52], ⟨245, true, (46983/100000)⟩⟩, ⟨.polynomial 48, [61, 59, 13], ⟨259, true, (423613/1000000)⟩⟩]
def state64 : List Endpoint := [⟨259, true, (423613/1000000)⟩, ⟨245, true, (46983/100000)⟩, ⟨34, true, (385989/1000000)⟩, ⟨24, true, (1863/5000)⟩, ⟨147, true, (27381/250000)⟩, ⟨347, true, (154849/1000000)⟩, ⟨247, true, (28157/125000)⟩, ⟨157, true, (160271/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 49, [5, 56, 54], ⟨345, true, (340849/1000000)⟩⟩, ⟨.polynomial 50, [55, 5, 8], ⟨145, true, (72559/200000)⟩⟩, ⟨.polynomial 51, [56, 55, 11], ⟨459, true, (38919/125000)⟩⟩, ⟨.polynomial 80, [6, 68, 21, 70, 49], ⟨26, true, (24809/250000)⟩⟩, ⟨.polynomial 92, [35, 21, 68, 67, 46], ⟨234, true, (25171/200000)⟩⟩, ⟨.polynomial 83, [62, 13, 41, 60, 16], ⟨138, true, (35303/200000)⟩⟩, ⟨.polynomial 6, [7, 59, 28, 60, 45], ⟨247, true, (2817/12500)⟩⟩, ⟨.polynomial 85, [6, 35, 66, 4, 47], ⟨349, true, (182231/500000)⟩⟩]
def state65 : List Endpoint := [⟨349, true, (182231/500000)⟩, ⟨247, true, (2817/12500)⟩, ⟨138, true, (35303/200000)⟩, ⟨234, true, (25171/200000)⟩, ⟨26, true, (24809/250000)⟩, ⟨459, true, (38919/125000)⟩, ⟨145, true, (72559/200000)⟩, ⟨345, true, (340849/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 7, [7, 61, 0, 62, 47], ⟨347, true, (6199/40000)⟩⟩, ⟨.polynomial 86, [7, 62, 63, 37, 48], ⟨147, true, (54767/500000)⟩⟩, ⟨.polynomial 90, [36, 7, 10, 64, 54], ⟨579, true, (125491/1000000)⟩⟩, ⟨.polynomial 10, [68, 65, 67, 9, 52], ⟨157, true, (4007/25000)⟩⟩, ⟨.polynomial 11, [11, 64, 69, 9, 52], ⟨359, true, (350093/1000000)⟩⟩, ⟨.polynomial 13, [45, 65, 79, 70, 33], ⟨15, true, (133149/1000000)⟩⟩, ⟨.polynomial 56, [73, 66, 49, 12, 29], ⟨149, true, (135787/1000000)⟩⟩, ⟨.polynomial 59, [14, 48, 13, 83, 72, 82, 31], ⟨56, true, (189933/1000000)⟩⟩]
def state66 : List Endpoint := [⟨56, true, (189933/1000000)⟩, ⟨149, true, (135787/1000000)⟩, ⟨15, true, (133149/1000000)⟩, ⟨359, true, (350093/1000000)⟩, ⟨157, true, (4007/25000)⟩, ⟨579, true, (125491/1000000)⟩, ⟨147, true, (54767/500000)⟩, ⟨347, true, (6199/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 61, [83, 39, 81, 17, 41, 78, 66], ⟨468, true, (187441/1000000)⟩⟩, ⟨.polynomial 63, [16, 78, 15, 51, 76, 79, 32], ⟨246, true, (180517/1000000)⟩⟩, ⟨.polynomial 65, [28, 53, 32, 77, 15, 73, 33], ⟨469, true, (283263/1000000)⟩⟩, ⟨.polynomial 24, [14, 7, 82, 75, 50, 73, 35], ⟨257, true, (151671/1000000)⟩⟩, ⟨.polynomial 25, [16, 87, 2], ⟨24, true, (372753/1000000)⟩⟩, ⟨.polynomial 27, [88, 86, 4], ⟨48, true, (373441/1000000)⟩⟩, ⟨.polynomial 28, [15, 2, 76], ⟨245, true, (470031/1000000)⟩⟩, ⟨.polynomial 72, [0, 40, 61], ⟨258, true, (12237/31250)⟩⟩]
def state67 : List Endpoint := [⟨258, true, (12237/31250)⟩, ⟨245, true, (470031/1000000)⟩, ⟨48, true, (373441/1000000)⟩, ⟨24, true, (372753/1000000)⟩, ⟨257, true, (151671/1000000)⟩, ⟨469, true, (283263/1000000)⟩, ⟨246, true, (180517/1000000)⟩, ⟨468, true, (187441/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 73, [6, 84, 5], ⟨249, true, (27839/50000)⟩⟩, ⟨.polynomial 30, [16, 81, 79], ⟨345, true, (13639/40000)⟩⟩, ⟨.polynomial 88, [41, 13, 63], ⟨139, false, (558107/1000000)⟩⟩, ⟨.polynomial 31, [81, 17, 15], ⟨145, true, (181407/500000)⟩⟩, ⟨.polynomial 32, [82, 81, 17], ⟨459, true, (311491/1000000)⟩⟩, ⟨.polynomial 75, [8, 75], ⟨28, true, (45763/250000)⟩⟩, ⟨.polynomial 33, [8, 81], ⟨248, true, (85443/500000)⟩⟩, ⟨.polynomial 34, [31, 81], ⟨59, true, (170329/1000000)⟩⟩]
def state68 : List Endpoint := [⟨59, true, (170329/1000000)⟩, ⟨248, true, (85443/500000)⟩, ⟨28, true, (45763/250000)⟩, ⟨459, true, (311491/1000000)⟩, ⟨145, true, (181407/500000)⟩, ⟨139, false, (558107/1000000)⟩, ⟨345, true, (13639/40000)⟩, ⟨249, true, (27839/50000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨59, true, (170329/1000000)⟩, ⟨248, true, (85443/500000)⟩, ⟨28, true, (45763/250000)⟩, ⟨459, true, (311491/1000000)⟩, ⟨145, true, (181407/500000)⟩, ⟨139, false, (558107/1000000)⟩, ⟨345, true, (13639/40000)⟩, ⟨249, true, (27839/50000)⟩, ⟨258, true, (12237/31250)⟩, ⟨245, true, (470031/1000000)⟩, ⟨48, true, (373441/1000000)⟩, ⟨24, true, (372753/1000000)⟩, ⟨257, true, (151671/1000000)⟩, ⟨246, true, (180517/1000000)⟩, ⟨468, true, (187441/1000000)⟩, ⟨56, true, (189933/1000000)⟩, ⟨149, true, (135787/1000000)⟩, ⟨15, true, (133149/1000000)⟩, ⟨347, true, (6199/40000)⟩, ⟨349, true, (182231/500000)⟩, ⟨247, true, (2817/12500)⟩, ⟨138, true, (35303/200000)⟩, ⟨234, true, (25171/200000)⟩, ⟨26, true, (24809/250000)⟩, ⟨259, true, (423613/1000000)⟩, ⟨34, true, (385989/1000000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨16, true, (121783/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27, 28, 32, 34, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [4], ⟨134, false, (318593/500000)⟩⟩, ⟨.polynomial 37, [7], ⟨135, false, (26361/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [47, 15, 63, 25, 2, 26, 5], ⟨569, true, (119013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [47, 59, 18, 26, 28, 25, 9], ⟨346, true, (200307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 0, 65, 66, 21, 55, 8], ⟨156, true, (221071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [45, 19, 64, 66, 16, 7], ⟨26, true, (24821/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [46, 20, 65, 67, 48, 12, 37], ⟨356, false, (430089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [46, 56, 62, 36, 16, 13, 11], ⟨456, true, (365389/1000000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (365389/1000000)⟩, ⟨356, false, (430089/1000000)⟩, ⟨26, true, (24821/250000)⟩, ⟨156, true, (221071/1000000)⟩, ⟨346, true, (200307/1000000)⟩, ⟨569, true, (119013/500000)⟩, ⟨135, false, (26361/40000)⟩, ⟨134, false, (318593/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [46, 56, 20, 28, 32, 11], ⟨579, true, (25113/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [46, 4, 64, 65, 67, 40, 30], ⟨368, true, (116437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [45, 58, 60, 28, 61, 14], ⟨157, true, (40071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [44, 2, 58, 59, 20, 18], ⟨247, true, (225617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [45, 3, 59, 60, 18, 31], ⟨347, true, (155003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [46, 4, 60, 61, 17, 29], ⟨147, true, (21911/200000)⟩⟩, ⟨.polynomial 77, [8, 75, 27], ⟨24, true, (372801/1000000)⟩⟩, ⟨.polynomial 0, [77, 76, 11], ⟨34, true, (386307/1000000)⟩⟩]
def state70 : List Endpoint := [⟨34, true, (386307/1000000)⟩, ⟨24, true, (372801/1000000)⟩, ⟨147, true, (21911/200000)⟩, ⟨347, true, (155003/1000000)⟩, ⟨247, true, (225617/1000000)⟩, ⟨157, true, (40071/250000)⟩, ⟨368, true, (116437/1000000)⟩, ⟨579, true, (25113/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 47, [4, 28, 64], ⟨245, true, (29393/62500)⟩⟩, ⟨.polynomial 48, [73, 71, 14], ⟨259, true, (212013/500000)⟩⟩, ⟨.polynomial 49, [5, 68, 66], ⟨345, true, (341003/1000000)⟩⟩, ⟨.polynomial 50, [67, 5, 8], ⟨145, true, (362839/1000000)⟩⟩, ⟨.polynomial 51, [68, 67, 11], ⟨459, true, (62313/200000)⟩⟩, ⟨.polynomial 80, [6, 80, 23, 82, 61], ⟨26, true, (99293/1000000)⟩⟩, ⟨.polynomial 92, [48, 23, 80, 79, 58], ⟨234, true, (125983/1000000)⟩⟩, ⟨.polynomial 83, [74, 13, 54, 72, 16], ⟨138, true, (44133/250000)⟩⟩]
def state71 : List Endpoint := [⟨138, true, (44133/250000)⟩, ⟨234, true, (125983/1000000)⟩, ⟨26, true, (99293/1000000)⟩, ⟨459, true, (62313/200000)⟩, ⟨145, true, (362839/1000000)⟩, ⟨345, true, (341003/1000000)⟩, ⟨259, true, (212013/500000)⟩, ⟨245, true, (29393/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 6, [7, 71, 31, 72, 57], ⟨247, true, (225673/1000000)⟩⟩, ⟨.polynomial 85, [6, 41, 78, 4, 59], ⟨349, true, (182371/500000)⟩⟩, ⟨.polynomial 7, [7, 73, 0, 74, 59], ⟨347, true, (15507/100000)⟩⟩, ⟨.polynomial 86, [7, 74, 75, 43, 60], ⟨147, true, (109561/1000000)⟩⟩, ⟨.polynomial 90, [40, 7, 10, 76, 66], ⟨579, true, (125637/1000000)⟩⟩, ⟨.polynomial 10, [80, 77, 79, 9, 64], ⟨157, true, (5009/31250)⟩⟩, ⟨.polynomial 13, [57, 76, 90, 81, 35], ⟨15, true, (5333/40000)⟩⟩, ⟨.polynomial 56, [84, 77, 61, 11, 29], ⟨149, true, (16979/125000)⟩⟩]
def state72 : List Endpoint := [⟨149, true, (16979/125000)⟩, ⟨15, true, (5333/40000)⟩, ⟨157, true, (5009/31250)⟩, ⟨579, true, (125637/1000000)⟩, ⟨147, true, (109561/1000000)⟩, ⟨347, true, (15507/100000)⟩, ⟨349, true, (182371/500000)⟩, ⟨247, true, (225673/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨149, true, (16979/125000)⟩, ⟨15, true, (5333/40000)⟩, ⟨157, true, (5009/31250)⟩, ⟨579, true, (125637/1000000)⟩, ⟨147, true, (109561/1000000)⟩, ⟨347, true, (15507/100000)⟩, ⟨349, true, (182371/500000)⟩, ⟨247, true, (225673/1000000)⟩, ⟨138, true, (44133/250000)⟩, ⟨234, true, (125983/1000000)⟩, ⟨26, true, (99293/1000000)⟩, ⟨459, true, (62313/200000)⟩, ⟨145, true, (362839/1000000)⟩, ⟨345, true, (341003/1000000)⟩, ⟨259, true, (212013/500000)⟩, ⟨245, true, (29393/62500)⟩, ⟨34, true, (386307/1000000)⟩, ⟨456, true, (365389/1000000)⟩, ⟨569, true, (119013/500000)⟩, ⟨135, false, (26361/40000)⟩, ⟨134, false, (318593/500000)⟩, ⟨248, true, (85443/500000)⟩, ⟨258, true, (12237/31250)⟩, ⟨48, true, (373441/1000000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨16, true, (121783/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨125, false, (377973835887/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨35, false, (204875971327/250000000000)⟩, ⟨34, false, (38927621877/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨24, false, (138719204199/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 29, 30, 31, 33, 40, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [13, 26, 12, 60, 49, 59, 20], ⟨56, true, (189989/1000000)⟩⟩, ⟨.polynomial 61, [60, 23, 58, 16, 24, 55, 43], ⟨468, true, (93911/500000)⟩⟩, ⟨.polynomial 63, [15, 55, 14, 29, 53, 56, 21], ⟨246, true, (36119/200000)⟩⟩, ⟨.polynomial 65, [20, 31, 21, 54, 14, 50, 22], ⟨469, true, (283707/1000000)⟩⟩, ⟨.polynomial 24, [13, 6, 59, 52, 28, 50, 24], ⟨257, true, (3793/25000)⟩⟩, ⟨.polynomial 25, [15, 64, 2], ⟨24, true, (46611/125000)⟩⟩, ⟨.polynomial 27, [65, 63, 4], ⟨48, true, (186911/500000)⟩⟩, ⟨.polynomial 28, [14, 2, 53], ⟨245, true, (470393/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (470393/1000000)⟩, ⟨48, true, (186911/500000)⟩, ⟨24, true, (46611/125000)⟩, ⟨257, true, (3793/25000)⟩, ⟨469, true, (283707/1000000)⟩, ⟨246, true, (36119/200000)⟩, ⟨468, true, (93911/500000)⟩, ⟨56, true, (189989/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 72, [0, 29, 38], ⟨258, true, (392279/1000000)⟩⟩, ⟨.polynomial 73, [6, 61, 5], ⟨249, true, (278651/500000)⟩⟩, ⟨.polynomial 30, [15, 58, 56], ⟨345, true, (34107/100000)⟩⟩, ⟨.polynomial 31, [57, 15, 13], ⟨145, true, (362849/1000000)⟩⟩, ⟨.polynomial 32, [58, 57, 15], ⟨459, true, (311637/1000000)⟩⟩, ⟨.polynomial 75, [7, 51], ⟨28, true, (91559/500000)⟩⟩, ⟨.polynomial 33, [7, 57], ⟨248, true, (8553/50000)⟩⟩, ⟨.polynomial 34, [29, 57], ⟨59, true, (34099/200000)⟩⟩]
def state74 : List Endpoint := [⟨59, true, (34099/200000)⟩, ⟨248, true, (8553/50000)⟩, ⟨28, true, (91559/500000)⟩, ⟨459, true, (311637/1000000)⟩, ⟨145, true, (362849/1000000)⟩, ⟨345, true, (34107/100000)⟩, ⟨249, true, (278651/500000)⟩, ⟨258, true, (392279/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 36, [4], ⟨134, false, (637151/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨135, false, (65893/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 15, 77, 28, 2, 32, 5], ⟨569, true, (59561/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [61, 73, 18, 29, 35, 28, 8], ⟨346, true, (200479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 0, 79, 80, 21, 69, 8], ⟨156, true, (553/2500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [59, 19, 78, 80, 15, 7], ⟨26, true, (2483/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [60, 20, 79, 81, 62, 11, 51], ⟨356, false, (53759/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [59, 69, 18, 30, 37, 10], ⟨579, true, (5027/40000)⟩⟩]
def state75 : List Endpoint := [⟨579, true, (5027/40000)⟩, ⟨356, false, (53759/125000)⟩, ⟨26, true, (2483/25000)⟩, ⟨156, true, (553/2500)⟩, ⟨346, true, (200479/1000000)⟩, ⟨569, true, (59561/250000)⟩, ⟨135, false, (65893/100000)⟩, ⟨134, false, (637151/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [59, 3, 77, 78, 80, 53, 32], ⟨368, true, (2911/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [58, 71, 73, 30, 74, 13], ⟨157, true, (16029/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [57, 2, 71, 72, 18, 16], ⟨247, true, (225811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [58, 3, 72, 73, 16, 33], ⟨347, true, (31017/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [59, 4, 73, 74, 16, 28], ⟨147, true, (109573/1000000)⟩⟩, ⟨.polynomial 77, [7, 88, 26], ⟨24, true, (74583/200000)⟩⟩, ⟨.polynomial 0, [90, 89, 10], ⟨34, true, (386479/1000000)⟩⟩, ⟨.polynomial 47, [4, 26, 77], ⟨245, true, (470531/1000000)⟩⟩]
def state76 : List Endpoint := [⟨245, true, (470531/1000000)⟩, ⟨34, true, (386479/1000000)⟩, ⟨24, true, (74583/200000)⟩, ⟨147, true, (109573/1000000)⟩, ⟨347, true, (31017/200000)⟩, ⟨247, true, (225811/1000000)⟩, ⟨157, true, (16029/100000)⟩, ⟨368, true, (2911/25000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨245, true, (470531/1000000)⟩, ⟨34, true, (386479/1000000)⟩, ⟨24, true, (74583/200000)⟩, ⟨147, true, (109573/1000000)⟩, ⟨347, true, (31017/200000)⟩, ⟨157, true, (16029/100000)⟩, ⟨368, true, (2911/25000)⟩, ⟨579, true, (5027/40000)⟩, ⟨356, false, (53759/125000)⟩, ⟨569, true, (59561/250000)⟩, ⟨135, false, (65893/100000)⟩, ⟨134, false, (637151/1000000)⟩, ⟨248, true, (8553/50000)⟩, ⟨28, true, (91559/500000)⟩, ⟨249, true, (278651/500000)⟩, ⟨258, true, (392279/1000000)⟩, ⟨48, true, (186911/500000)⟩, ⟨257, true, (3793/25000)⟩, ⟨149, true, (16979/125000)⟩, ⟨15, true, (5333/40000)⟩, ⟨123, true, (306157/1000000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨16, true, (121783/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨139, true, (126257/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨128, false, (398172055623/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨48, false, (520623/1000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨25, false, (611663444973/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7343049701/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (32263489437/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 17, 18, 22, 23, 25, 27, 32, 33, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 48, [45, 43, 9], ⟨259, true, (106061/250000)⟩⟩, ⟨.polynomial 49, [5, 40, 38], ⟨345, true, (68217/200000)⟩⟩, ⟨.polynomial 50, [39, 5, 7], ⟨145, true, (362863/1000000)⟩⟩, ⟨.polynomial 51, [40, 39, 10], ⟨459, true, (12467/40000)⟩⟩, ⟨.polynomial 80, [6, 52, 17, 54, 36], ⟨26, true, (3973/40000)⟩⟩, ⟨.polynomial 92, [25, 17, 52, 51, 34], ⟨234, true, (2521/20000)⟩⟩, ⟨.polynomial 83, [46, 12, 31, 44, 14], ⟨138, true, (88271/500000)⟩⟩, ⟨.polynomial 6, [7, 43, 21, 44, 33], ⟨247, true, (225841/1000000)⟩⟩]
def state77 : List Endpoint := [⟨247, true, (225841/1000000)⟩, ⟨138, true, (88271/500000)⟩, ⟨234, true, (2521/20000)⟩, ⟨26, true, (3973/40000)⟩, ⟨459, true, (12467/40000)⟩, ⟨145, true, (362863/1000000)⟩, ⟨345, true, (68217/200000)⟩, ⟨259, true, (106061/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 85, [6, 26, 50, 4, 35], ⟨349, true, (36489/100000)⟩⟩, ⟨.polynomial 7, [7, 45, 0, 46, 35], ⟨347, true, (155121/1000000)⟩⟩, ⟨.polynomial 86, [7, 46, 47, 28, 36], ⟨147, true, (13697/125000)⟩⟩, ⟨.polynomial 90, [28, 7, 10, 48, 41], ⟨579, true, (125713/1000000)⟩⟩, ⟨.polynomial 10, [52, 49, 51, 9, 40], ⟨157, true, (160293/1000000)⟩⟩, ⟨.polynomial 55, [34, 10, 32, 55, 23], ⟨14, true, (13229/50000)⟩⟩, ⟨.polynomial 56, [56, 49, 38, 11, 24], ⟨149, true, (8491/62500)⟩⟩, ⟨.polynomial 61, [65, 30, 63, 15, 31, 60, 49], ⟨468, true, (94011/500000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (94011/500000)⟩, ⟨149, true, (8491/62500)⟩, ⟨14, true, (13229/50000)⟩, ⟨157, true, (160293/1000000)⟩, ⟨579, true, (125713/1000000)⟩, ⟨147, true, (13697/125000)⟩, ⟨347, true, (155121/1000000)⟩, ⟨349, true, (36489/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [14, 60, 13, 39, 58, 61, 26], ⟨246, true, (180637/1000000)⟩⟩, ⟨.polynomial 94, [18, 4, 3, 56, 38, 54, 28], ⟨57, true, (45193/250000)⟩⟩, ⟨.polynomial 24, [12, 5, 64, 57, 38, 55, 29], ⟨257, true, (75873/500000)⟩⟩, ⟨.polynomial 25, [14, 69, 2], ⟨24, true, (186481/500000)⟩⟩, ⟨.polynomial 27, [70, 68, 4], ⟨48, true, (187011/500000)⟩⟩, ⟨.polynomial 28, [13, 2, 58], ⟨245, true, (470587/1000000)⟩⟩, ⟨.polynomial 30, [12, 61, 59], ⟨345, true, (341121/1000000)⟩⟩, ⟨.polynomial 31, [60, 12, 10], ⟨145, true, (362869/1000000)⟩⟩]
def state79 : List Endpoint := [⟨145, true, (362869/1000000)⟩, ⟨345, true, (341121/1000000)⟩, ⟨245, true, (470587/1000000)⟩, ⟨48, true, (187011/500000)⟩, ⟨24, true, (186481/500000)⟩, ⟨257, true, (75873/500000)⟩, ⟨57, true, (45193/250000)⟩, ⟨246, true, (180637/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨145, true, (362869/1000000)⟩, ⟨345, true, (341121/1000000)⟩, ⟨245, true, (470587/1000000)⟩, ⟨48, true, (187011/500000)⟩, ⟨24, true, (186481/500000)⟩, ⟨257, true, (75873/500000)⟩, ⟨57, true, (45193/250000)⟩, ⟨246, true, (180637/1000000)⟩, ⟨149, true, (8491/62500)⟩, ⟨157, true, (160293/1000000)⟩, ⟨579, true, (125713/1000000)⟩, ⟨147, true, (13697/125000)⟩, ⟨347, true, (155121/1000000)⟩, ⟨247, true, (225841/1000000)⟩, ⟨138, true, (88271/500000)⟩, ⟨259, true, (106061/250000)⟩, ⟨13, true, (307783/1000000)⟩, ⟨16, true, (121783/1000000)⟩, ⟨236, true, (120157/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, false, (423253988697/1000000000000)⟩, ⟨145, false, (66048417953/125000000000)⟩, ⟨345, false, (49616775381/100000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (149770531859/250000000000)⟩, ⟨13, false, (37472142883/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (123080812251/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17, 23, 45, 46, 47, 49, 50, 51, 52, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 32, [28, 27, 10], ⟨459, true, (311713/1000000)⟩⟩, ⟨.polynomial 37, [2], ⟨135, false, (658879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [27, 31, 19, 42, 8, 32, 11], ⟨567, true, (29263/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [27, 32, 37, 21, 5, 4, 3], ⟨456, true, (18279/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [27, 32, 9, 17, 19, 3], ⟨579, true, (125733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [27, 33, 35, 17, 23, 12, 40], ⟨267, true, (28629/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [28, 34, 36, 18, 37, 6], ⟨157, true, (80147/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [28, 0, 18, 35, 39, 26, 21], ⟨378, true, (129893/1000000)⟩⟩]
def state80 : List Endpoint := [⟨378, true, (129893/1000000)⟩, ⟨157, true, (80147/500000)⟩, ⟨267, true, (28629/250000)⟩, ⟨579, true, (125733/1000000)⟩, ⟨456, true, (18279/50000)⟩, ⟨567, true, (29263/250000)⟩, ⟨135, false, (658879/1000000)⟩, ⟨459, true, (311713/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [28, 3, 35, 36, 8, 16], ⟨147, true, (54791/500000)⟩⟩]
def state81 : List Endpoint := [⟨147, true, (54791/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-186481/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-187011/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-106061/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((658879/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((658879/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((688287/1000000),[]), (1,[3, 12])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-125733/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-54791/500000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-307783/1000000),[])]
def factor30 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-8491/62500),[])]
def factor31 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((31721/50000),[]), (1,[3, 6])]
def factor32 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-121783/1000000),[])]
def factor33 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-180637/1000000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-129893/1000000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-45193/250000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-28629/250000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-29263/250000),[])]
def factor38 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (186481/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((186481/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (187011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((187011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨259, true, (106061/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((106061/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (341121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((341121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (658879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((658879/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (311713/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((311713/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (125733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((125733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (54791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((54791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨13, true, (307783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((307783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (8491/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((8491/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (18279/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((18279/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (121783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((121783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (180637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((180637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (129893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((129893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (45193/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((45193/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (28629/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((28629/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (29263/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((29263/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((118663/500000),(68501/200000)), ((169509/500000),(370189/1000000)), ((11516/15625),(378631/500000)), ((509083/1000000),(4421/8000)), ((21773/31250),(22041/31250)), ((314187/500000),(631839/1000000)), ((308691/1000000),(32121/100000)), ((12051/50000),(50293/200000)), ((690531/1000000),(704127/1000000)), ((686387/1000000),(712811/1000000)), ((870699/1000000),1), ((148681/1000000),(55771/250000)), ((80787/500000),(166643/1000000)), ((845363/1000000),(424017/500000))]

def box0 : Box := [((9999/62500),(479781/1000000)), ((66117/500000),(215577/500000)), ((134947/250000),(102671/125000)), ((253677/500000),(130791/200000)), ((278239/500000),(807387/1000000)), ((56733/100000),(431639/500000)), ((220179/1000000),(10039/20000)), ((14143/62500),(479781/1000000)), ((146121/250000),(52349/62500)), ((61111/100000),(220/251)), ((771593/1000000),1), ((134951/1000000),(279933/1000000)), ((66117/500000),(380367/1000000)), ((149709/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(134013/1000000)⟩, ⟨1,0,true,(9999/62500)⟩, ⟨2,1,true,(66117/500000)⟩, ⟨3,3,true,(253677/500000)⟩, ⟨3,11,false,(279933/1000000)⟩, ⟨4,12,true,(66117/500000)⟩, ⟨5,11,true,(134951/1000000)⟩, ⟨6,4,true,(278239/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((9999/62500),(479781/1000000)), ((66117/500000),(215577/500000)), ((134947/250000),(820811/1000000)), ((253677/500000),(298553/500000)), ((278239/500000),(749703/1000000)), ((56733/100000),(812911/1000000)), ((220179/1000000),(10039/20000)), ((14143/62500),(479781/1000000)), ((146121/250000),(52349/62500)), ((61111/100000),(220/251)), ((776969/1000000),1), ((134951/1000000),(279933/1000000)), ((66117/500000),(244727/1000000)), ((149709/200000),(969959/1000000))]
def cutGroup1 : List Cut := [⟨7,2,false,(820811/1000000)⟩, ⟨7,10,true,(776969/1000000)⟩, ⟨8,4,false,(387259/500000)⟩, ⟨9,4,false,(749703/1000000)⟩, ⟨10,3,false,(298553/500000)⟩, ⟨10,12,false,(244727/1000000)⟩, ⟨10,13,false,(969959/1000000)⟩, ⟨11,5,false,(812911/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((9999/62500),(479781/1000000)), ((66117/500000),(215577/500000)), ((134947/250000),(820811/1000000)), ((253677/500000),(298553/500000)), ((278239/500000),(371021/500000)), ((56733/100000),(812911/1000000)), ((114057/500000),(477921/1000000)), ((12051/50000),(479781/1000000)), ((146121/250000),(760471/1000000)), ((631301/1000000),(815333/1000000)), ((776969/1000000),1), ((134951/1000000),(279933/1000000)), ((66117/500000),(244727/1000000)), ((383847/500000),(969959/1000000))]
def cutGroup2 : List Cut := [⟨11,13,true,(383847/500000)⟩, ⟨12,6,false,(477921/1000000)⟩, ⟨13,8,false,(760471/1000000)⟩, ⟨14,9,false,(815333/1000000)⟩, ⟨15,9,true,(631301/1000000)⟩, ⟨16,7,true,(12051/50000)⟩, ⟨17,6,true,(114057/500000)⟩, ⟨18,4,false,(371021/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((9999/62500),(6764/15625)), ((66117/500000),(215577/500000)), ((278239/500000),(798721/1000000)), ((253677/500000),(298553/500000)), ((278239/500000),(371021/500000)), ((56733/100000),(812911/1000000)), ((114057/500000),(477921/1000000)), ((12051/50000),(221427/500000)), ((160831/250000),(760471/1000000)), ((686387/1000000),(815333/1000000)), ((776969/1000000),1), ((135061/1000000),(279933/1000000)), ((28487/200000),(244727/1000000)), ((383847/500000),(969959/1000000))]
def cutGroup3 : List Cut := [⟨18,8,true,(160831/250000)⟩, ⟨19,9,true,(686387/1000000)⟩, ⟨20,7,false,(221427/500000)⟩, ⟨21,2,true,(278239/500000)⟩, ⟨22,11,true,(135061/1000000)⟩, ⟨23,2,false,(798721/1000000)⟩, ⟨24,0,false,(6764/15625)⟩, ⟨24,12,true,(28487/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((118663/500000),(421863/1000000)), ((80787/500000),(94249/250000)), ((580367/1000000),(12298/15625)), ((253677/500000),(298553/500000)), ((278239/500000),(371021/500000)), ((295339/500000),(812911/1000000)), ((114057/500000),(477921/1000000)), ((12051/50000),(221427/500000)), ((160831/250000),(760471/1000000)), ((686387/1000000),(815333/1000000)), ((776969/1000000),1), ((135061/1000000),(279933/1000000)), ((28487/200000),(244727/1000000)), ((383847/500000),(969959/1000000))]
def cutGroup4 : List Cut := [⟨25,1,true,(28487/200000)⟩, ⟨26,1,false,(94249/250000)⟩, ⟨27,2,true,(580367/1000000)⟩, ⟨27,5,true,(295339/500000)⟩, ⟨28,2,false,(12298/15625)⟩, ⟨1,0,true,(118663/500000)⟩, ⟨2,1,true,(80787/500000)⟩, ⟨29,0,false,(421863/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((118663/500000),(421863/1000000)), ((80787/500000),(370189/1000000)), ((580367/1000000),(12298/15625)), ((509083/1000000),(298553/500000)), ((37031/62500),(371021/500000)), ((314187/500000),(812911/1000000)), ((114057/500000),(477921/1000000)), ((12051/50000),(221427/500000)), ((160831/250000),(760471/1000000)), ((686387/1000000),(815333/1000000)), ((840607/1000000),1), ((148681/1000000),(55771/250000)), ((80787/500000),(244727/1000000)), ((383847/500000),(969959/1000000))]
def cutGroup5 : List Cut := [⟨29,5,true,(314187/500000)⟩, ⟨3,3,true,(509083/1000000)⟩, ⟨3,11,false,(55771/250000)⟩, ⟨4,12,true,(80787/500000)⟩, ⟨5,1,false,(370189/1000000)⟩, ⟨5,11,true,(148681/1000000)⟩, ⟨6,4,true,(37031/62500)⟩, ⟨7,10,true,(840607/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((118663/500000),(421863/1000000)), ((80787/500000),(370189/1000000)), ((580367/1000000),(378631/500000)), ((509083/1000000),(4421/8000)), ((122753/200000),(22041/31250)), ((314187/500000),(766101/1000000)), ((114057/500000),(477921/1000000)), ((12051/50000),(221427/500000)), ((160831/250000),(760471/1000000)), ((686387/1000000),(815333/1000000)), ((840607/1000000),1), ((148681/1000000),(55771/250000)), ((80787/500000),(209801/1000000)), ((383847/500000),(424017/500000))]
def cutGroup6 : List Cut := [⟨8,2,false,(378631/500000)⟩, ⟨8,4,false,(73459/100000)⟩, ⟨9,4,false,(22041/31250)⟩, ⟨10,3,false,(4421/8000)⟩, ⟨10,4,true,(122753/200000)⟩, ⟨10,12,false,(209801/1000000)⟩, ⟨10,13,false,(424017/500000)⟩, ⟨30,5,false,(766101/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((118663/500000),(68501/200000)), ((80787/500000),(370189/1000000)), ((11516/15625),(378631/500000)), ((509083/1000000),(4421/8000)), ((21773/31250),(22041/31250)), ((314187/500000),(631839/1000000)), ((308691/1000000),(105227/250000)), ((12051/50000),(221427/500000)), ((160831/250000),(760471/1000000)), ((686387/1000000),(815333/1000000)), ((840607/1000000),1), ((148681/1000000),(55771/250000)), ((80787/500000),(166643/1000000)), ((845363/1000000),(424017/500000))]
def cutGroup7 : List Cut := [⟨11,4,true,(21773/31250)⟩, ⟨11,5,false,(631839/1000000)⟩, ⟨11,12,false,(166643/1000000)⟩, ⟨11,13,true,(845363/1000000)⟩, ⟨31,6,false,(105227/250000)⟩, ⟨32,0,false,(68501/200000)⟩, ⟨32,6,true,(308691/1000000)⟩, ⟨12,2,true,(11516/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((118663/500000),(68501/200000)), ((16563/50000),(370189/1000000)), ((11516/15625),(378631/500000)), ((509083/1000000),(4421/8000)), ((21773/31250),(22041/31250)), ((314187/500000),(631839/1000000)), ((308691/1000000),(32121/100000)), ((12051/50000),(50293/200000)), ((160831/250000),(704127/1000000)), ((686387/1000000),(149727/200000)), ((870699/1000000),1), ((148681/1000000),(55771/250000)), ((80787/500000),(166643/1000000)), ((845363/1000000),(424017/500000))]
def cutGroup8 : List Cut := [⟨12,6,false,(32121/100000)⟩, ⟨12,7,false,(50293/200000)⟩, ⟨33,1,true,(16563/50000)⟩, ⟨34,10,true,(870699/1000000)⟩, ⟨13,8,false,(704127/1000000)⟩, ⟨13,9,false,(393839/500000)⟩, ⟨14,9,false,(768431/1000000)⟩, ⟨35,9,false,(149727/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨36,1,true,(169509/500000)⟩, ⟨37,8,true,(690531/1000000)⟩, ⟨37,9,false,(712811/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  exact coordinate_false p hbox hs hstate81


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpmp
