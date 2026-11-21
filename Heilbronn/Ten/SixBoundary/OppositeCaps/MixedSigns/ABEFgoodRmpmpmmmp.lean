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

/-! The scalar contradiction of the AB/EF route Rmpmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb20 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,3,9) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (5,9,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (1,9,5,4,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,9)
def clause : Clause := [[(1,[125]), (-1,[129]), (-1,[259]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def terms : SignedPoly := earSupportTerms (5,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.2
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 5 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 37, 34], ⟨347, false, (376583/1000000)⟩⟩, ⟨.polynomial 1, [54, 39, 53, 42, 8], ⟨235, true, (135221/1000000)⟩⟩, ⟨.polynomial 2, [54, 41, 52, 42, 6], ⟨234, true, (1207/12500)⟩⟩, ⟨.polynomial 3, [52, 34, 51, 37, 5], ⟨247, true, (124489/1000000)⟩⟩, ⟨.polynomial 4, [53, 34, 52, 36, 6], ⟨249, true, (35153/125000)⟩⟩, ⟨.polynomial 5, [46, 36, 45, 39, 7], ⟨347, true, (11843/100000)⟩⟩, ⟨.polynomial 6, [47, 36, 46, 38, 8], ⟨349, true, (32881/125000)⟩⟩, ⟨.polynomial 7, [73, 41, 68, 44, 15], ⟨57, true, (1937/15625)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (1937/15625)⟩, ⟨349, true, (32881/125000)⟩, ⟨347, true, (11843/100000)⟩, ⟨249, true, (35153/125000)⟩, ⟨247, true, (124489/1000000)⟩, ⟨234, true, (1207/12500)⟩, ⟨235, true, (135221/1000000)⟩, ⟨347, false, (376583/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 42, 45, 43, 16], ⟨157, true, (11843/100000)⟩⟩, ⟨.polynomial 9, [50, 37, 47, 41, 11], ⟨359, true, (32881/125000)⟩⟩, ⟨.polynomial 10, [75, 38, 66, 48, 13], ⟨15, true, (1207/12500)⟩⟩, ⟨.polynomial 11, [63, 39, 54, 49, 22], ⟨139, true, (3551/20000)⟩⟩, ⟨.polynomial 12, [60, 40, 55, 47, 23], ⟨149, true, (9143/62500)⟩⟩, ⟨.polynomial 13, [54, 70, 48, 77, 51, 73, 20], ⟨56, true, (52809/500000)⟩⟩, ⟨.polynomial 14, [54, 56, 1, 65, 7, 59, 17], ⟨246, true, (114127/1000000)⟩⟩, ⟨.polynomial 15, [50, 57, 43, 0, 47, 60, 15], ⟨256, true, (14717/125000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (14717/125000)⟩, ⟨246, true, (114127/1000000)⟩, ⟨56, true, (52809/500000)⟩, ⟨149, true, (9143/62500)⟩, ⟨139, true, (3551/20000)⟩, ⟨15, true, (1207/12500)⟩, ⟨359, true, (32881/125000)⟩, ⟨157, true, (11843/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 60, 51, 66, 54, 63, 23], ⟨258, true, (20603/125000)⟩⟩, ⟨.polynomial 17, [45, 67, 5, 0, 7, 61, 23], ⟨289, true, (126987/1000000)⟩⟩, ⟨.polynomial 18, [78, 0, 73, 13, 77, 60, 39], ⟨468, true, (5761/50000)⟩⟩, ⟨.polynomial 19, [64, 12, 44, 16, 61, 59, 28], ⟨346, true, (1301/10000)⟩⟩, ⟨.polynomial 20, [86, 49, 78, 14, 82, 54, 25], ⟨47, true, (6703/62500)⟩⟩, ⟨.polynomial 21, [62, 45, 59, 50, 61, 48, 23], ⟨379, true, (190739/1000000)⟩⟩, ⟨.polynomial 22, [86, 82, 2], ⟨34, true, (3161/10000)⟩⟩, ⟨.polynomial 23, [2, 15, 57], ⟨45, true, (40527/125000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (40527/125000)⟩, ⟨34, true, (3161/10000)⟩, ⟨379, true, (190739/1000000)⟩, ⟨47, true, (6703/62500)⟩, ⟨346, true, (1301/10000)⟩, ⟨468, true, (5761/50000)⟩, ⟨289, true, (126987/1000000)⟩, ⟨258, true, (20603/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 79, 5], ⟨48, true, (15061/50000)⟩⟩, ⟨.polynomial 25, [19, 62, 59], ⟨345, true, (30443/100000)⟩⟩, ⟨.polynomial 26, [60, 57, 17], ⟨145, true, (30443/100000)⟩⟩, ⟨.polynomial 27, [67, 26], ⟨137, true, (69099/250000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (69557/100000)⟩⟩, ⟨.polynomial 29, [3], ⟨135, false, (69557/100000)⟩⟩, ⟨.polynomial 30, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 31, [], ⟨159, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (69557/100000)⟩, ⟨134, false, (69557/100000)⟩, ⟨137, true, (69099/250000)⟩, ⟨145, true, (30443/100000)⟩, ⟨345, true, (30443/100000)⟩, ⟨48, true, (15061/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [55, 17, 92, 99, 88, 75, 19], ⟨169, true, (125251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [55, 17, 19, 100, 10, 30, 7], ⟨346, true, (162037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 76, 88, 101, 100, 32, 24], ⟨356, true, (212937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 1, 95, 99, 24, 73, 8], ⟨156, true, (39379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 1, 22, 100, 11, 75, 69], ⟨468, true, (28717/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 73, 94, 101, 13, 11, 10], ⟨456, true, (153609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [55, 72, 30, 17, 106, 35, 36], ⟨237, true, (50101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 65, 94, 96, 107, 91, 89], ⟨236, true, (28993/250000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨237, true, (50101/500000)⟩, ⟨456, true, (153609/500000)⟩, ⟨468, true, (28717/200000)⟩, ⟨156, true, (39379/250000)⟩, ⟨356, true, (212937/1000000)⟩, ⟨346, true, (162037/1000000)⟩, ⟨169, true, (125251/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨237, true, (50101/500000)⟩, ⟨456, true, (153609/500000)⟩, ⟨468, true, (28717/200000)⟩, ⟨156, true, (39379/250000)⟩, ⟨169, true, (125251/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (69557/100000)⟩, ⟨134, false, (69557/100000)⟩, ⟨137, true, (69099/250000)⟩, ⟨145, true, (30443/100000)⟩, ⟨345, true, (30443/100000)⟩, ⟨45, true, (40527/125000)⟩, ⟨379, true, (190739/1000000)⟩, ⟨47, true, (6703/62500)⟩, ⟨256, true, (14717/125000)⟩, ⟨56, true, (52809/500000)⟩, ⟨149, true, (9143/62500)⟩, ⟨15, true, (1207/12500)⟩, ⟨349, true, (32881/125000)⟩, ⟨347, true, (11843/100000)⟩, ⟨247, true, (124489/1000000)⟩, ⟨234, true, (1207/12500)⟩, ⟨235, true, (135221/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 24, 26, 27, 29, 33, 34, 36, 37, 38, 40, 41, 42, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 90, 92, 94, 95, 96, 97, 100, 103, 104, 105, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [34, 50, 59, 22, 57, 18, 45], ⟨179, true, (125251/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [31, 6, 57, 59, 24, 56, 21], ⟨346, true, (287/1600)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [32, 7, 58, 60, 3, 12, 16], ⟨367, true, (143741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [32, 53, 55, 24, 74, 16], ⟨57, true, (131443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [33, 54, 56, 25, 59, 31], ⟨147, false, (152137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [34, 55, 57, 26, 58, 16], ⟨157, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [33, 0, 53, 56, 29, 30, 68], ⟨237, true, (13311/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [34, 1, 54, 57, 19, 62], ⟨347, true, (61317/500000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (61317/500000)⟩, ⟨237, true, (13311/100000)⟩, ⟨157, true, (61317/500000)⟩, ⟨147, false, (152137/500000)⟩, ⟨57, true, (131443/1000000)⟩, ⟨367, true, (143741/1000000)⟩, ⟨346, true, (287/1600)⟩, ⟨179, true, (125251/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [34, 52, 54, 58, 75, 25, 71], ⟨67, true, (19099/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [35, 53, 55, 59, 36, 54], ⟨157, false, (321647/1000000)⟩⟩, ⟨.polynomial 32, [58, 17], ⟨589, true, (241439/1000000)⟩⟩, ⟨.polynomial 33, [68, 44], ⟨149, true, (73393/500000)⟩⟩, ⟨.polynomial 34, [81, 3, 9], ⟨37, true, (83059/250000)⟩⟩, ⟨.polynomial 35, [28, 9, 63], ⟨45, true, (331691/1000000)⟩⟩, ⟨.polynomial 36, [81, 78, 17], ⟨48, true, (65917/200000)⟩⟩, ⟨.polynomial 37, [15, 73, 66], ⟨123, true, (75493/250000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (75493/250000)⟩, ⟨48, true, (65917/200000)⟩, ⟨45, true, (331691/1000000)⟩, ⟨37, true, (83059/250000)⟩, ⟨149, true, (73393/500000)⟩, ⟨589, true, (241439/1000000)⟩, ⟨157, false, (321647/1000000)⟩, ⟨67, true, (19099/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [32, 74, 20], ⟨125, true, (92063/250000)⟩⟩, ⟨.polynomial 39, [75, 73, 22], ⟨129, true, (311251/1000000)⟩⟩, ⟨.polynomial 0, [10, 70, 68], ⟨345, true, (154317/500000)⟩⟩, ⟨.polynomial 40, [69, 66, 13], ⟨145, true, (154317/500000)⟩⟩, ⟨.polynomial 1, [43, 73, 4, 1, 29], ⟨235, true, (24339/125000)⟩⟩, ⟨.polynomial 2, [5, 75, 82, 76, 49], ⟨234, true, (12457/125000)⟩⟩, ⟨.polynomial 5, [3, 69, 77, 72, 49], ⟨347, true, (123329/1000000)⟩⟩, ⟨.polynomial 7, [94, 73, 9, 75, 52], ⟨57, true, (132679/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (132679/1000000)⟩, ⟨347, true, (123329/1000000)⟩, ⟨234, true, (12457/125000)⟩, ⟨235, true, (24339/125000)⟩, ⟨145, true, (154317/500000)⟩, ⟨345, true, (154317/500000)⟩, ⟨129, true, (311251/1000000)⟩, ⟨125, true, (92063/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [10, 69, 43, 72, 51], ⟨59, true, (51359/500000)⟩⟩, ⟨.polynomial 8, [78, 75, 77, 5, 54], ⟨157, true, (123329/1000000)⟩⟩, ⟨.polynomial 9, [7, 71, 79, 74, 53], ⟨359, true, (267947/1000000)⟩⟩, ⟨.polynomial 42, [11, 15, 9, 82, 60], ⟨139, true, (102951/500000)⟩⟩, ⟨.polynomial 12, [88, 73, 10, 8, 60], ⟨149, true, (3363/20000)⟩⟩, ⟨.polynomial 13, [10, 95, 9, 98, 82, 96, 38], ⟨56, true, (70507/500000)⟩⟩, ⟨.polynomial 43, [11, 88, 10, 30, 85, 46, 38], ⟨246, true, (166763/1000000)⟩⟩, ⟨.polynomial 15, [11, 87, 76, 0, 79, 89, 56], ⟨256, true, (33037/250000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (33037/250000)⟩, ⟨246, true, (166763/1000000)⟩, ⟨56, true, (70507/500000)⟩, ⟨149, true, (3363/20000)⟩, ⟨139, true, (102951/500000)⟩, ⟨359, true, (267947/1000000)⟩, ⟨157, true, (123329/1000000)⟩, ⟨59, true, (51359/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [92, 5, 3, 11, 14, 13, 40], ⟨249, true, (367797/1000000)⟩⟩, ⟨.polynomial 45, [19, 5, 81, 103, 8, 88, 41], ⟨49, true, (274691/1000000)⟩⟩, ⟨.polynomial 46, [87, 101, 53, 32, 104, 36, 73], ⟨146, true, (40991/250000)⟩⟩, ⟨.polynomial 47, [106, 82, 54, 12, 105, 85, 43], ⟨47, true, (117387/1000000)⟩⟩, ⟨.polynomial 48, [15, 83, 19, 13, 20, 86, 44], ⟨247, true, (131701/1000000)⟩⟩, ⟨.polynomial 49, [20, 83, 82, 0, 19, 87, 68], ⟨147, true, (10019/100000)⟩⟩, ⟨.polynomial 50, [16, 12, 98, 90, 22, 88, 47], ⟨257, true, (30357/250000)⟩⟩, ⟨.polynomial 21, [20, 38, 92, 85, 94, 83, 66], ⟨379, true, (213331/1000000)⟩⟩]
def state9 : List Endpoint := [⟨379, true, (213331/1000000)⟩, ⟨257, true, (30357/250000)⟩, ⟨147, true, (10019/100000)⟩, ⟨247, true, (131701/1000000)⟩, ⟨47, true, (117387/1000000)⟩, ⟨146, true, (40991/250000)⟩, ⟨49, true, (274691/1000000)⟩, ⟨249, true, (367797/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨379, true, (213331/1000000)⟩, ⟨257, true, (30357/250000)⟩, ⟨147, true, (10019/100000)⟩, ⟨247, true, (131701/1000000)⟩, ⟨47, true, (117387/1000000)⟩, ⟨146, true, (40991/250000)⟩, ⟨49, true, (274691/1000000)⟩, ⟨249, true, (367797/1000000)⟩, ⟨256, true, (33037/250000)⟩, ⟨246, true, (166763/1000000)⟩, ⟨56, true, (70507/500000)⟩, ⟨149, true, (3363/20000)⟩, ⟨359, true, (267947/1000000)⟩, ⟨157, true, (123329/1000000)⟩, ⟨57, true, (132679/1000000)⟩, ⟨347, true, (123329/1000000)⟩, ⟨234, true, (12457/125000)⟩, ⟨235, true, (24339/125000)⟩, ⟨129, true, (311251/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (65917/200000)⟩, ⟨37, true, (83059/250000)⟩, ⟨589, true, (241439/1000000)⟩, ⟨157, false, (321647/1000000)⟩, ⟨237, true, (13311/100000)⟩, ⟨147, false, (152137/500000)⟩, ⟨156, true, (39379/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (69557/100000)⟩, ⟨15, true, (1207/12500)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 22, 24, 25, 27, 29, 30, 33, 35, 44, 46, 47, 48, 59, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [4, 14, 54], ⟨45, true, (171533/500000)⟩⟩, ⟨.polynomial 51, [4, 2, 55], ⟨245, true, (346129/1000000)⟩⟩, ⟨.polynomial 52, [10, 63, 28], ⟨125, true, (47833/125000)⟩⟩, ⟨.polynomial 25, [18, 59, 57], ⟨345, true, (309329/1000000)⟩⟩, ⟨.polynomial 53, [33, 16, 31], ⟨139, false, (676623/1000000)⟩⟩, ⟨.polynomial 26, [59, 7, 18], ⟨145, true, (316519/1000000)⟩⟩, ⟨.polynomial 54, [34], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 55, [35], ⟨358, true, (1/5)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨145, true, (316519/1000000)⟩, ⟨139, false, (676623/1000000)⟩, ⟨345, true, (309329/1000000)⟩, ⟨125, true, (47833/125000)⟩, ⟨245, true, (346129/1000000)⟩, ⟨45, true, (171533/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [6, 36], ⟨258, true, (6547/25000)⟩⟩, ⟨.polynomial 28, [3], ⟨134, false, (683481/1000000)⟩⟩, ⟨.polynomial 29, [6], ⟨135, false, (690671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [58, 20, 79, 84, 41, 8, 5], ⟨156, true, (5149/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 20, 22, 85, 78, 30, 62], ⟨169, true, (137603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 73, 77, 86, 85, 30, 25], ⟨356, true, (2533/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [59, 74, 78, 87, 35, 38, 14], ⟨367, true, (89973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [60, 75, 79, 88, 8, 6, 37], ⟨568, true, (287379/1000000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (287379/1000000)⟩, ⟨367, true, (89973/500000)⟩, ⟨356, true, (2533/10000)⟩, ⟨169, true, (137603/1000000)⟩, ⟨156, true, (5149/31250)⟩, ⟨135, false, (690671/1000000)⟩, ⟨134, false, (683481/1000000)⟩, ⟨258, true, (6547/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 2, 26, 86, 36, 74, 69], ⟨468, true, (161371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 65, 82, 84, 91, 36, 80], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [57, 72, 19, 21, 37, 8, 7], ⟨137, false, (111123/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 73, 20, 22, 37, 30, 69], ⟨179, true, (135641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [55, 74, 76, 35, 92, 19], ⟨57, true, (134559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 75, 77, 36, 3, 30, 29], ⟨267, true, (6483/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 76, 78, 37, 79, 16], ⟨157, true, (15579/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 0, 25, 77, 39, 40, 42], ⟨237, true, (150029/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (150029/1000000)⟩, ⟨157, true, (15579/125000)⟩, ⟨267, true, (6483/50000)⟩, ⟨57, true, (134559/1000000)⟩, ⟨179, true, (135641/1000000)⟩, ⟨137, false, (111123/200000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (161371/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [57, 1, 26, 78, 20, 83], ⟨347, true, (127397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [57, 74, 76, 79, 24, 31], ⟨47, true, (122183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 75, 77, 80, 94, 36, 90], ⟨67, true, (3203/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [59, 76, 78, 81, 25, 34], ⟨247, true, (35301/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [60, 77, 79, 82, 33, 16, 15], ⟨167, true, (148189/1000000)⟩⟩, ⟨.polynomial 57, [99, 39, 15], ⟨35, true, (243657/500000)⟩⟩, ⟨.polynomial 34, [100, 3, 15], ⟨37, true, (187721/500000)⟩⟩, ⟨.polynomial 35, [5, 10, 85], ⟨45, true, (174871/500000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (174871/500000)⟩, ⟨37, true, (187721/500000)⟩, ⟨35, true, (243657/500000)⟩, ⟨167, true, (148189/1000000)⟩, ⟨247, true, (35301/250000)⟩, ⟨67, true, (3203/31250)⟩, ⟨47, true, (122183/1000000)⟩, ⟨347, true, (127397/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [100, 97, 15], ⟨48, true, (347371/1000000)⟩⟩, ⟨.polynomial 58, [43, 98, 17], ⟨58, true, (521393/1000000)⟩⟩, ⟨.polynomial 37, [16, 95, 89], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 59, [7, 36, 89], ⟨245, true, (22227/62500)⟩⟩, ⟨.polynomial 38, [44, 97, 24], ⟨125, true, (97479/250000)⟩⟩, ⟨.polynomial 60, [98, 15, 8], ⟨127, true, (370849/1000000)⟩⟩, ⟨.polynomial 39, [99, 98, 25], ⟨129, true, (323603/1000000)⟩⟩, ⟨.polynomial 0, [14, 95, 93], ⟨345, true, (313397/1000000)⟩⟩]
def state14 : List Endpoint := [⟨345, true, (313397/1000000)⟩, ⟨129, true, (323603/1000000)⟩, ⟨127, true, (370849/1000000)⟩, ⟨125, true, (97479/250000)⟩, ⟨245, true, (22227/62500)⟩, ⟨123, true, (304809/1000000)⟩, ⟨58, true, (521393/1000000)⟩, ⟨48, true, (347371/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨345, true, (313397/1000000)⟩, ⟨129, true, (323603/1000000)⟩, ⟨127, true, (370849/1000000)⟩, ⟨125, true, (97479/250000)⟩, ⟨245, true, (22227/62500)⟩, ⟨123, true, (304809/1000000)⟩, ⟨58, true, (521393/1000000)⟩, ⟨48, true, (347371/1000000)⟩, ⟨45, true, (174871/500000)⟩, ⟨37, true, (187721/500000)⟩, ⟨35, true, (243657/500000)⟩, ⟨67, true, (3203/31250)⟩, ⟨237, true, (150029/1000000)⟩, ⟨157, true, (15579/125000)⟩, ⟨179, true, (135641/1000000)⟩, ⟨137, false, (111123/200000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨568, true, (287379/1000000)⟩, ⟨356, true, (2533/10000)⟩, ⟨156, true, (5149/31250)⟩, ⟨135, false, (690671/1000000)⟩, ⟨134, false, (683481/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨139, false, (676623/1000000)⟩, ⟨379, true, (213331/1000000)⟩, ⟨257, true, (30357/250000)⟩, ⟨147, true, (10019/100000)⟩, ⟨256, true, (33037/250000)⟩, ⟨149, true, (3363/20000)⟩, ⟨234, true, (12457/125000)⟩, ⟨589, true, (241439/1000000)⟩, ⟨157, false, (321647/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (1207/12500)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 20, 21, 22, 24, 26, 28, 29, 30, 32, 35, 40, 41, 42, 48, 51, 56, 62, 63, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [58, 26, 13], ⟨145, true, (158911/500000)⟩⟩, ⟨.polynomial 1, [30, 62, 6, 1, 22], ⟨235, true, (101771/500000)⟩⟩, ⟨.polynomial 2, [7, 64, 69, 65, 41], ⟨234, true, (100039/1000000)⟩⟩, ⟨.polynomial 5, [3, 29, 66, 61, 41], ⟨347, true, (128121/1000000)⟩⟩, ⟨.polynomial 7, [14, 62, 12, 64, 44], ⟨57, true, (34593/250000)⟩⟩, ⟨.polynomial 41, [13, 59, 40, 61, 43], ⟨59, true, (52851/500000)⟩⟩, ⟨.polynomial 61, [10, 60, 9, 62, 44], ⟨259, true, (252159/1000000)⟩⟩, ⟨.polynomial 8, [68, 65, 67, 6, 47], ⟨157, true, (124847/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (124847/1000000)⟩, ⟨259, true, (252159/1000000)⟩, ⟨59, true, (52851/500000)⟩, ⟨57, true, (34593/250000)⟩, ⟨347, true, (128121/1000000)⟩, ⟨234, true, (100039/1000000)⟩, ⟨235, true, (101771/500000)⟩, ⟨145, true, (158911/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [8, 62, 69, 64, 46], ⟨359, true, (134367/500000)⟩⟩, ⟨.polynomial 10, [83, 63, 78, 70, 32], ⟨15, true, (98469/1000000)⟩⟩, ⟨.polynomial 42, [15, 38, 11, 73, 53], ⟨139, true, (21997/100000)⟩⟩, ⟨.polynomial 12, [77, 65, 12, 10, 53], ⟨149, true, (176291/1000000)⟩⟩, ⟨.polynomial 62, [37, 38, 14, 70, 43], ⟨247, true, (145049/1000000)⟩⟩, ⟨.polynomial 13, [13, 83, 12, 86, 74, 84, 34], ⟨56, true, (145407/1000000)⟩⟩, ⟨.polynomial 63, [28, 87, 38, 84, 3, 25, 29], ⟨69, true, (9899/100000)⟩⟩, ⟨.polynomial 43, [15, 80, 14, 31, 78, 42, 35], ⟨246, true, (180563/1000000)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (180563/1000000)⟩, ⟨69, true, (9899/100000)⟩, ⟨56, true, (145407/1000000)⟩, ⟨247, true, (145049/1000000)⟩, ⟨149, true, (176291/1000000)⟩, ⟨139, true, (21997/100000)⟩, ⟨15, true, (98469/1000000)⟩, ⟨359, true, (134367/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [15, 80, 70, 0, 72, 81, 52], ⟨256, true, (5447/40000)⟩⟩, ⟨.polynomial 45, [25, 6, 73, 91, 11, 80, 37], ⟨49, true, (58207/200000)⟩⟩, ⟨.polynomial 64, [22, 7, 74, 23, 11, 81, 38], ⟨249, true, (396091/1000000)⟩⟩, ⟨.polynomial 47, [29, 45, 9, 15, 93, 77, 39], ⟨47, true, (31631/250000)⟩⟩, ⟨.polynomial 49, [23, 75, 74, 7, 21, 78, 52], ⟨259, true, (262417/1000000)⟩⟩, ⟨.polynomial 49, [24, 76, 75, 8, 22, 79, 62], ⟨147, true, (106039/1000000)⟩⟩, ⟨.polynomial 50, [19, 14, 88, 82, 27, 80, 43], ⟨257, true, (124253/1000000)⟩⟩, ⟨.polynomial 65, [45, 93, 29, 82, 95, 42, 72], ⟨168, true, (3761/40000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (3761/40000)⟩, ⟨257, true, (124253/1000000)⟩, ⟨147, true, (106039/1000000)⟩, ⟨259, true, (262417/1000000)⟩, ⟨47, true, (31631/250000)⟩, ⟨249, true, (396091/1000000)⟩, ⟨49, true, (58207/200000)⟩, ⟨256, true, (5447/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [24, 38, 85, 79, 87, 77, 62], ⟨379, true, (220179/1000000)⟩⟩, ⟨.polynomial 66, [98, 11, 43], ⟨35, true, (491707/1000000)⟩⟩, ⟨.polynomial 23, [6, 21, 84], ⟨45, true, (44737/125000)⟩⟩, ⟨.polynomial 67, [13, 95, 44], ⟨58, true, (262893/500000)⟩⟩, ⟨.polynomial 51, [15, 5, 86], ⟨245, true, (181151/500000)⟩⟩, ⟨.polynomial 52, [12, 94, 48], ⟨125, true, (393943/1000000)⟩⟩, ⟨.polynomial 25, [26, 90, 88], ⟨345, true, (314121/1000000)⟩⟩, ⟨.polynomial 53, [51, 22, 64], ⟨139, false, (670937/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, false, (670937/1000000)⟩, ⟨345, true, (314121/1000000)⟩, ⟨125, true, (393943/1000000)⟩, ⟨245, true, (181151/500000)⟩, ⟨58, true, (262893/500000)⟩, ⟨45, true, (44737/125000)⟩, ⟨35, true, (491707/1000000)⟩, ⟨379, true, (220179/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨139, false, (670937/1000000)⟩, ⟨345, true, (314121/1000000)⟩, ⟨125, true, (393943/1000000)⟩, ⟨245, true, (181151/500000)⟩, ⟨58, true, (262893/500000)⟩, ⟨45, true, (44737/125000)⟩, ⟨35, true, (491707/1000000)⟩, ⟨379, true, (220179/1000000)⟩, ⟨168, true, (3761/40000)⟩, ⟨257, true, (124253/1000000)⟩, ⟨147, true, (106039/1000000)⟩, ⟨259, true, (262417/1000000)⟩, ⟨249, true, (396091/1000000)⟩, ⟨49, true, (58207/200000)⟩, ⟨256, true, (5447/40000)⟩, ⟨246, true, (180563/1000000)⟩, ⟨69, true, (9899/100000)⟩, ⟨56, true, (145407/1000000)⟩, ⟨247, true, (145049/1000000)⟩, ⟨149, true, (176291/1000000)⟩, ⟨15, true, (98469/1000000)⟩, ⟨359, true, (134367/500000)⟩, ⟨157, true, (124847/1000000)⟩, ⟨347, true, (128121/1000000)⟩, ⟨234, true, (100039/1000000)⟩, ⟨235, true, (101771/500000)⟩, ⟨129, true, (323603/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (347371/1000000)⟩, ⟨37, true, (187721/500000)⟩, ⟨237, true, (150029/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 29, 30, 33, 37, 39, 41, 44, 54, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [58, 10, 22], ⟨145, true, (161943/500000)⟩⟩, ⟨.polynomial 56, [4, 36], ⟨258, true, (274117/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (338057/500000)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (685879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [56, 19, 75, 79, 24, 6, 3], ⟨156, true, (42169/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 19, 22, 80, 74, 31, 59], ⟨169, true, (35399/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 70, 22, 81, 12, 31, 27], ⟨356, true, (262787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 71, 23, 82, 36, 37, 14], ⟨367, true, (6237/31250)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (6237/31250)⟩, ⟨356, true, (262787/1000000)⟩, ⟨169, true, (35399/250000)⟩, ⟨156, true, (42169/250000)⟩, ⟨135, false, (685879/1000000)⟩, ⟨134, false, (338057/500000)⟩, ⟨258, true, (274117/1000000)⟩, ⟨145, true, (161943/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [58, 72, 24, 83, 12, 6, 40], ⟨568, true, (58989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 2, 26, 82, 37, 71, 66], ⟨468, true, (10579/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 18, 78, 80, 86, 37, 77], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [55, 69, 20, 29, 38, 8, 7], ⟨137, false, (275297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 70, 21, 30, 38, 31, 66], ⟨179, true, (3477/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [53, 71, 73, 36, 19, 18], ⟨57, true, (140447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [54, 72, 74, 37, 75, 13], ⟨157, true, (2517/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 0, 25, 73, 39, 40, 42], ⟨237, true, (76699/500000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (76699/500000)⟩, ⟨157, true, (2517/20000)⟩, ⟨57, true, (140447/1000000)⟩, ⟨179, true, (3477/25000)⟩, ⟨137, false, (275297/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨468, true, (10579/62500)⟩, ⟨568, true, (58989/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [54, 1, 26, 74, 17, 79], ⟨347, true, (32879/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [54, 70, 72, 75, 22, 30], ⟨47, true, (128349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [55, 71, 73, 76, 89, 35, 34], ⟨67, true, (2091/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [56, 72, 74, 77, 22, 31], ⟨247, true, (149999/1000000)⟩⟩, ⟨.polynomial 57, [93, 37, 13], ⟨35, true, (250597/500000)⟩⟩, ⟨.polynomial 34, [94, 2, 13], ⟨37, true, (198567/500000)⟩⟩, ⟨.polynomial 35, [4, 8, 80], ⟨45, true, (90449/250000)⟩⟩, ⟨.polynomial 36, [94, 91, 13], ⟨48, true, (5551/15625)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (5551/15625)⟩, ⟨45, true, (90449/250000)⟩, ⟨37, true, (198567/500000)⟩, ⟨35, true, (250597/500000)⟩, ⟨247, true, (149999/1000000)⟩, ⟨67, true, (2091/20000)⟩, ⟨47, true, (128349/1000000)⟩, ⟨347, true, (32879/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 58, [41, 92, 15], ⟨58, true, (66669/125000)⟩⟩, ⟨.polynomial 37, [14, 90, 84], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 59, [6, 35, 84], ⟨245, true, (91813/250000)⟩⟩, ⟨.polynomial 38, [41, 92, 22], ⟨125, true, (397851/1000000)⟩⟩, ⟨.polynomial 39, [93, 92, 22], ⟨129, true, (81899/250000)⟩⟩, ⟨.polynomial 0, [12, 89, 87], ⟨345, true, (79379/250000)⟩⟩, ⟨.polynomial 40, [88, 40, 15], ⟨145, true, (324889/1000000)⟩⟩, ⟨.polynomial 1, [55, 92, 5, 1, 28], ⟨235, true, (208029/1000000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (208029/1000000)⟩, ⟨145, true, (324889/1000000)⟩, ⟨345, true, (79379/250000)⟩, ⟨129, true, (81899/250000)⟩, ⟨125, true, (397851/1000000)⟩, ⟨245, true, (91813/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨58, true, (66669/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨235, true, (208029/1000000)⟩, ⟨145, true, (324889/1000000)⟩, ⟨345, true, (79379/250000)⟩, ⟨129, true, (81899/250000)⟩, ⟨125, true, (397851/1000000)⟩, ⟨245, true, (91813/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨58, true, (66669/125000)⟩, ⟨48, true, (5551/15625)⟩, ⟨45, true, (90449/250000)⟩, ⟨37, true, (198567/500000)⟩, ⟨35, true, (250597/500000)⟩, ⟨67, true, (2091/20000)⟩, ⟨237, true, (76699/500000)⟩, ⟨179, true, (3477/25000)⟩, ⟨137, false, (275297/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨568, true, (58989/200000)⟩, ⟨356, true, (262787/1000000)⟩, ⟨156, true, (42169/250000)⟩, ⟨135, false, (685879/1000000)⟩, ⟨134, false, (338057/500000)⟩, ⟨139, false, (670937/1000000)⟩, ⟨379, true, (220179/1000000)⟩, ⟨147, true, (106039/1000000)⟩, ⟨259, true, (262417/1000000)⟩, ⟨249, true, (396091/1000000)⟩, ⟨256, true, (5447/40000)⟩, ⟨149, true, (176291/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 19, 20, 21, 23, 25, 27, 28, 29, 32, 39, 42, 43, 44, 46, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 2, [6, 60, 65, 61, 37], ⟨234, true, (50043/500000)⟩⟩, ⟨.polynomial 68, [6, 54, 27, 57, 36], ⟨247, true, (75489/500000)⟩⟩, ⟨.polynomial 5, [4, 26, 63, 58, 38], ⟨347, true, (33039/250000)⟩⟩, ⟨.polynomial 7, [14, 59, 12, 61, 41], ⟨57, true, (7133/50000)⟩⟩, ⟨.polynomial 8, [63, 60, 62, 5, 42], ⟨157, true, (1969/15625)⟩⟩, ⟨.polynomial 9, [7, 57, 64, 59, 41], ⟨359, true, (53883/200000)⟩⟩, ⟨.polynomial 10, [78, 58, 73, 65, 28], ⟨15, true, (12413/125000)⟩⟩, ⟨.polynomial 42, [13, 35, 10, 68, 48], ⟨139, true, (44973/200000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (44973/200000)⟩, ⟨15, true, (12413/125000)⟩, ⟨359, true, (53883/200000)⟩, ⟨157, true, (1969/15625)⟩, ⟨57, true, (7133/50000)⟩, ⟨347, true, (33039/250000)⟩, ⟨247, true, (75489/500000)⟩, ⟨234, true, (50043/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [72, 60, 11, 9, 48], ⟨149, true, (180591/1000000)⟩⟩, ⟨.polynomial 13, [11, 77, 10, 80, 68, 78, 30], ⟨56, true, (14853/100000)⟩⟩, ⟨.polynomial 63, [24, 81, 33, 78, 2, 22, 25], ⟨69, true, (5169/50000)⟩⟩, ⟨.polynomial 43, [13, 74, 12, 27, 72, 38, 31], ⟨246, true, (93171/500000)⟩⟩, ⟨.polynomial 15, [13, 74, 64, 0, 66, 75, 46], ⟨256, true, (5537/40000)⟩⟩, ⟨.polynomial 64, [18, 5, 67, 19, 38, 74, 33], ⟨249, true, (411891/1000000)⟩⟩, ⟨.polynomial 47, [25, 38, 7, 11, 86, 70, 34], ⟨47, true, (2689/20000)⟩⟩, ⟨.polynomial 49, [19, 68, 67, 13, 18, 71, 46], ⟨259, true, (2143/8000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (2143/8000)⟩, ⟨47, true, (2689/20000)⟩, ⟨249, true, (411891/1000000)⟩, ⟨256, true, (5537/40000)⟩, ⟨246, true, (93171/500000)⟩, ⟨69, true, (5169/50000)⟩, ⟨56, true, (14853/100000)⟩, ⟨149, true, (180591/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [20, 69, 68, 14, 19, 72, 55], ⟨147, true, (21649/200000)⟩⟩, ⟨.polynomial 50, [16, 12, 81, 75, 23, 73, 38], ⟨257, true, (125837/1000000)⟩⟩, ⟨.polynomial 65, [47, 86, 25, 75, 88, 37, 65], ⟨168, true, (95709/1000000)⟩⟩, ⟨.polynomial 21, [21, 33, 78, 72, 80, 70, 55], ⟨379, true, (223113/1000000)⟩⟩, ⟨.polynomial 66, [91, 10, 38], ⟨35, true, (504317/1000000)⟩⟩, ⟨.polynomial 23, [6, 17, 77], ⟨45, true, (37011/100000)⟩⟩, ⟨.polynomial 67, [12, 88, 39], ⟨58, true, (21459/40000)⟩⟩, ⟨.polynomial 51, [21, 5, 79], ⟨245, true, (73963/200000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (73963/200000)⟩, ⟨58, true, (21459/40000)⟩, ⟨45, true, (37011/100000)⟩, ⟨35, true, (504317/1000000)⟩, ⟨379, true, (223113/1000000)⟩, ⟨168, true, (95709/1000000)⟩, ⟨257, true, (125837/1000000)⟩, ⟨147, true, (21649/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [11, 87, 43], ⟨125, true, (400101/1000000)⟩⟩, ⟨.polynomial 25, [22, 83, 81], ⟨345, true, (79539/250000)⟩⟩, ⟨.polynomial 53, [46, 20, 58], ⟨139, false, (83183/125000)⟩⟩, ⟨.polynomial 26, [83, 10, 22], ⟨145, true, (327261/1000000)⟩⟩, ⟨.polynomial 56, [4, 61], ⟨258, true, (279801/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (672739/1000000)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (170461/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [81, 19, 100, 104, 24, 6, 3], ⟨156, true, (17057/100000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (17057/100000)⟩, ⟨135, false, (170461/250000)⟩, ⟨134, false, (672739/1000000)⟩, ⟨258, true, (279801/1000000)⟩, ⟨145, true, (327261/1000000)⟩, ⟨139, false, (83183/125000)⟩, ⟨345, true, (79539/250000)⟩, ⟨125, true, (400101/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 19, 22, 105, 99, 35, 84], ⟨169, true, (143499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 95, 22, 106, 12, 33, 27], ⟨356, true, (267997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 96, 23, 107, 44, 47, 14], ⟨367, true, (3218/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 97, 24, 108, 31, 17, 86], ⟨567, true, (53723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [84, 98, 25, 109, 13, 7, 66], ⟨568, true, (59611/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 3, 27, 108, 45, 97, 92], ⟨468, true, (173189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [83, 1, 104, 28, 84, 71], ⟨456, false, (542057/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [83, 20, 105, 107, 113, 45, 104], ⟨236, true, (119203/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (119203/1000000)⟩, ⟨456, false, (542057/1000000)⟩, ⟨468, true, (173189/1000000)⟩, ⟨568, true, (59611/200000)⟩, ⟨567, true, (53723/500000)⟩, ⟨367, true, (3218/15625)⟩, ⟨356, true, (267997/1000000)⟩, ⟨169, true, (143499/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨236, true, (119203/1000000)⟩, ⟨456, false, (542057/1000000)⟩, ⟨468, true, (173189/1000000)⟩, ⟨568, true, (59611/200000)⟩, ⟨567, true, (53723/500000)⟩, ⟨367, true, (3218/15625)⟩, ⟨356, true, (267997/1000000)⟩, ⟨169, true, (143499/1000000)⟩, ⟨156, true, (17057/100000)⟩, ⟨135, false, (170461/250000)⟩, ⟨134, false, (672739/1000000)⟩, ⟨145, true, (327261/1000000)⟩, ⟨139, false, (83183/125000)⟩, ⟨345, true, (79539/250000)⟩, ⟨245, true, (73963/200000)⟩, ⟨45, true, (37011/100000)⟩, ⟨35, true, (504317/1000000)⟩, ⟨379, true, (223113/1000000)⟩, ⟨257, true, (125837/1000000)⟩, ⟨147, true, (21649/200000)⟩, ⟨259, true, (2143/8000)⟩, ⟨47, true, (2689/20000)⟩, ⟨249, true, (411891/1000000)⟩, ⟨256, true, (5537/40000)⟩, ⟨69, true, (5169/50000)⟩, ⟨56, true, (14853/100000)⟩, ⟨149, true, (180591/1000000)⟩, ⟨15, true, (12413/125000)⟩, ⟨347, true, (33039/250000)⟩, ⟨247, true, (75489/500000)⟩, ⟨234, true, (50043/500000)⟩, ⟨235, true, (208029/1000000)⟩, ⟨129, true, (81899/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 37, 38, 39, 40, 43, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [48, 62, 68, 0, 29, 28, 19], ⟨467, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [48, 62, 19, 30, 33, 27, 58], ⟨179, true, (140593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [45, 63, 65, 30, 18, 17], ⟨57, true, (2891/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [46, 64, 66, 31, 67, 14], ⟨157, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [45, 0, 23, 65, 34, 35, 37], ⟨237, true, (30951/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [46, 1, 24, 66, 18, 71], ⟨347, true, (33381/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [7, 10, 5, 67, 16, 15, 68], ⟨137, false, (547101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [47, 63, 65, 68, 81, 32, 31], ⟨67, true, (26509/250000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (26509/250000)⟩, ⟨137, false, (547101/1000000)⟩, ⟨347, true, (33381/250000)⟩, ⟨237, true, (30951/200000)⟩, ⟨157, true, (15801/125000)⟩, ⟨57, true, (2891/20000)⟩, ⟨179, true, (140593/1000000)⟩, ⟨467, true, (23527/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [48, 64, 66, 69, 22, 30], ⟨247, true, (15461/100000)⟩⟩, ⟨.polynomial 57, [85, 34, 15], ⟨35, true, (509527/1000000)⟩⟩, ⟨.polynomial 34, [86, 2, 15], ⟨37, true, (101247/250000)⟩⟩, ⟨.polynomial 35, [32, 8, 72], ⟨45, true, (93/250)⟩⟩, ⟨.polynomial 36, [86, 83, 14], ⟨48, true, (359189/1000000)⟩⟩, ⟨.polynomial 58, [38, 84, 16], ⟨58, true, (107917/200000)⟩⟩, ⟨.polynomial 37, [14, 82, 76], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 59, [6, 33, 76], ⟨245, true, (373447/1000000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (373447/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨58, true, (107917/200000)⟩, ⟨48, true, (359189/1000000)⟩, ⟨45, true, (93/250)⟩, ⟨37, true, (101247/250000)⟩, ⟨35, true, (509527/1000000)⟩, ⟨247, true, (15461/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [39, 84, 24], ⟨125, true, (80399/200000)⟩⟩, ⟨.polynomial 39, [85, 84, 24], ⟨129, true, (329499/1000000)⟩⟩, ⟨.polynomial 0, [12, 81, 79], ⟨345, true, (79881/250000)⟩⟩, ⟨.polynomial 40, [80, 38, 15], ⟨145, true, (327653/1000000)⟩⟩, ⟨.polynomial 1, [50, 84, 5, 1, 30], ⟨235, true, (42007/200000)⟩⟩, ⟨.polynomial 2, [6, 86, 91, 87, 63], ⟨234, true, (25023/250000)⟩⟩, ⟨.polynomial 68, [6, 80, 44, 83, 62], ⟨247, true, (2427/15625)⟩⟩, ⟨.polynomial 5, [4, 42, 89, 84, 64], ⟨347, true, (133787/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (133787/1000000)⟩, ⟨247, true, (2427/15625)⟩, ⟨234, true, (25023/250000)⟩, ⟨235, true, (42007/200000)⟩, ⟨145, true, (327653/1000000)⟩, ⟨345, true, (79881/250000)⟩, ⟨129, true, (329499/1000000)⟩, ⟨125, true, (80399/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [14, 85, 12, 87, 67], ⟨57, true, (36431/250000)⟩⟩, ⟨.polynomial 41, [13, 82, 52, 84, 66], ⟨59, true, (55371/500000)⟩⟩, ⟨.polynomial 8, [90, 87, 89, 6, 69], ⟨157, true, (126473/1000000)⟩⟩, ⟨.polynomial 9, [8, 84, 91, 86, 68], ⟨359, true, (269747/1000000)⟩⟩, ⟨.polynomial 10, [105, 85, 100, 92, 40], ⟨15, true, (2503/25000)⟩⟩, ⟨.polynomial 42, [14, 55, 11, 95, 75], ⟨139, true, (227321/1000000)⟩⟩, ⟨.polynomial 12, [99, 87, 12, 10, 75], ⟨149, true, (7297/40000)⟩⟩, ⟨.polynomial 13, [12, 104, 11, 107, 95, 105, 41], ⟨56, true, (29987/200000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (29987/200000)⟩, ⟨149, true, (7297/40000)⟩, ⟨139, true, (227321/1000000)⟩, ⟨15, true, (2503/25000)⟩, ⟨359, true, (269747/1000000)⟩, ⟨157, true, (126473/1000000)⟩, ⟨59, true, (55371/500000)⟩, ⟨57, true, (36431/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [30, 108, 49, 105, 2, 24, 25], ⟨69, true, (105883/1000000)⟩⟩, ⟨.polynomial 43, [14, 101, 13, 33, 99, 56, 42], ⟨246, true, (37933/200000)⟩⟩, ⟨.polynomial 15, [14, 101, 91, 0, 93, 102, 73], ⟨256, true, (139491/1000000)⟩⟩, ⟨.polynomial 45, [23, 5, 94, 112, 9, 101, 44], ⟨49, true, (309227/1000000)⟩⟩, ⟨.polynomial 64, [20, 6, 95, 21, 56, 102, 45], ⟨249, true, (84247/200000)⟩⟩, ⟨.polynomial 69, [96, 26, 11, 13, 1, 100, 88], ⟨379, true, (113453/500000)⟩⟩, ⟨.polynomial 47, [28, 57, 9, 14, 115, 99, 47], ⟨47, true, (34647/250000)⟩⟩, ⟨.polynomial 49, [22, 97, 96, 16, 21, 100, 75], ⟨259, true, (271053/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (271053/1000000)⟩, ⟨47, true, (34647/250000)⟩, ⟨379, true, (113453/500000)⟩, ⟨249, true, (84247/200000)⟩, ⟨49, true, (309227/1000000)⟩, ⟨256, true, (139491/1000000)⟩, ⟨246, true, (37933/200000)⟩, ⟨69, true, (105883/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨259, true, (271053/1000000)⟩, ⟨47, true, (34647/250000)⟩, ⟨379, true, (113453/500000)⟩, ⟨249, true, (84247/200000)⟩, ⟨256, true, (139491/1000000)⟩, ⟨246, true, (37933/200000)⟩, ⟨69, true, (105883/1000000)⟩, ⟨56, true, (29987/200000)⟩, ⟨149, true, (7297/40000)⟩, ⟨15, true, (2503/25000)⟩, ⟨359, true, (269747/1000000)⟩, ⟨157, true, (126473/1000000)⟩, ⟨57, true, (36431/250000)⟩, ⟨347, true, (133787/1000000)⟩, ⟨247, true, (2427/15625)⟩, ⟨234, true, (25023/250000)⟩, ⟨235, true, (42007/200000)⟩, ⟨129, true, (329499/1000000)⟩, ⟨125, true, (80399/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨58, true, (107917/200000)⟩, ⟨48, true, (359189/1000000)⟩, ⟨37, true, (101247/250000)⟩, ⟨237, true, (30951/200000)⟩, ⟨568, true, (59611/200000)⟩, ⟨356, true, (267997/1000000)⟩, ⟨156, true, (17057/100000)⟩, ⟨135, false, (170461/250000)⟩, ⟨134, false, (672739/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 29, 35, 43, 46, 48, 49, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [18, 53, 52, 14, 17, 56, 39], ⟨147, true, (109529/1000000)⟩⟩, ⟨.polynomial 50, [16, 12, 65, 59, 20, 57, 29], ⟨257, true, (7909/62500)⟩⟩, ⟨.polynomial 65, [31, 70, 22, 59, 72, 28, 49], ⟨168, true, (96571/1000000)⟩⟩, ⟨.polynomial 66, [74, 10, 28], ⟨35, true, (127733/250000)⟩⟩, ⟨.polynomial 23, [5, 16, 60], ⟨45, true, (11791/31250)⟩⟩, ⟨.polynomial 67, [12, 71, 29], ⟨58, true, (54099/100000)⟩⟩, ⟨.polynomial 51, [20, 4, 62], ⟨245, true, (46859/125000)⟩⟩, ⟨.polynomial 52, [11, 70, 33], ⟨125, true, (403061/1000000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (403061/1000000)⟩, ⟨245, true, (46859/125000)⟩, ⟨58, true, (54099/100000)⟩, ⟨45, true, (11791/31250)⟩, ⟨35, true, (127733/250000)⟩, ⟨168, true, (96571/1000000)⟩, ⟨257, true, (7909/62500)⟩, ⟨147, true, (109529/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [21, 66, 64], ⟨345, true, (319787/1000000)⟩⟩, ⟨.polynomial 53, [36, 19, 41], ⟨139, false, (661097/1000000)⟩⟩, ⟨.polynomial 26, [66, 9, 21], ⟨145, true, (164501/500000)⟩⟩, ⟨.polynomial 56, [4, 44], ⟨258, true, (283627/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (335499/500000)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (680213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [64, 19, 83, 87, 23, 6, 3], ⟨156, true, (859/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 19, 22, 88, 82, 32, 67], ⟨169, true, (14439/100000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (14439/100000)⟩, ⟨156, true, (859/5000)⟩, ⟨135, false, (680213/1000000)⟩, ⟨134, false, (335499/500000)⟩, ⟨258, true, (283627/1000000)⟩, ⟨145, true, (164501/500000)⟩, ⟨139, false, (661097/1000000)⟩, ⟨345, true, (319787/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 78, 22, 89, 12, 32, 26], ⟨356, true, (54099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [65, 79, 23, 90, 39, 40, 19], ⟨367, true, (208807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 80, 24, 91, 30, 16, 69], ⟨567, true, (108243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [67, 81, 25, 92, 13, 7, 49], ⟨568, true, (74929/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 3, 27, 91, 41, 80, 75], ⟨468, true, (43787/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [66, 1, 87, 28, 67, 54], ⟨456, false, (10827/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 19, 88, 90, 96, 41, 87], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [66, 80, 86, 0, 37, 36, 22], ⟨467, true, (597/5000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (597/5000)⟩, ⟨236, true, (14901/125000)⟩, ⟨456, false, (10827/20000)⟩, ⟨468, true, (43787/250000)⟩, ⟨568, true, (74929/250000)⟩, ⟨567, true, (108243/1000000)⟩, ⟨367, true, (208807/1000000)⟩, ⟨356, true, (54099/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 80, 22, 38, 41, 32, 76], ⟨179, true, (35319/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [63, 81, 83, 38, 21, 20], ⟨57, true, (73417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [64, 82, 84, 39, 85, 15], ⟨157, true, (15837/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 0, 26, 83, 42, 43, 46], ⟨237, true, (155403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [64, 1, 27, 84, 19, 89], ⟨347, true, (16821/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [7, 10, 5, 85, 16, 15, 86], ⟨137, false, (545539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [65, 81, 83, 86, 99, 37, 36], ⟨67, true, (106809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [66, 82, 84, 87, 24, 34], ⟨247, true, (78729/500000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (78729/500000)⟩, ⟨67, true, (106809/1000000)⟩, ⟨137, false, (545539/1000000)⟩, ⟨347, true, (16821/125000)⟩, ⟨237, true, (155403/1000000)⟩, ⟨157, true, (15837/125000)⟩, ⟨57, true, (73417/500000)⟩, ⟨179, true, (35319/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨247, true, (78729/500000)⟩, ⟨67, true, (106809/1000000)⟩, ⟨137, false, (545539/1000000)⟩, ⟨347, true, (16821/125000)⟩, ⟨237, true, (155403/1000000)⟩, ⟨157, true, (15837/125000)⟩, ⟨57, true, (73417/500000)⟩, ⟨179, true, (35319/250000)⟩, ⟨236, true, (14901/125000)⟩, ⟨468, true, (43787/250000)⟩, ⟨568, true, (74929/250000)⟩, ⟨367, true, (208807/1000000)⟩, ⟨356, true, (54099/200000)⟩, ⟨169, true, (14439/100000)⟩, ⟨156, true, (859/5000)⟩, ⟨135, false, (680213/1000000)⟩, ⟨134, false, (335499/500000)⟩, ⟨139, false, (661097/1000000)⟩, ⟨257, true, (7909/62500)⟩, ⟨147, true, (109529/1000000)⟩, ⟨259, true, (271053/1000000)⟩, ⟨47, true, (34647/250000)⟩, ⟨379, true, (113453/500000)⟩, ⟨249, true, (84247/200000)⟩, ⟨256, true, (139491/1000000)⟩, ⟨56, true, (29987/200000)⟩, ⟨149, true, (7297/40000)⟩, ⟨15, true, (2503/25000)⟩, ⟨234, true, (25023/250000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 19, 22, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [71, 25, 12], ⟨35, true, (51343/100000)⟩⟩, ⟨.polynomial 34, [72, 2, 12], ⟨37, true, (51077/125000)⟩⟩, ⟨.polynomial 35, [23, 8, 58], ⟨45, true, (189211/500000)⟩⟩, ⟨.polynomial 36, [72, 69, 12], ⟨48, true, (90287/250000)⟩⟩, ⟨.polynomial 58, [29, 70, 14], ⟨58, true, (542651/1000000)⟩⟩, ⟨.polynomial 37, [13, 68, 62], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 59, [6, 24, 62], ⟨245, true, (188501/500000)⟩⟩, ⟨.polynomial 38, [31, 70, 21], ⟨125, true, (404291/1000000)⟩⟩]
def state37 : List Endpoint := [⟨125, true, (404291/1000000)⟩, ⟨245, true, (188501/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨58, true, (542651/1000000)⟩, ⟨48, true, (90287/250000)⟩, ⟨45, true, (189211/500000)⟩, ⟨37, true, (51077/125000)⟩, ⟨35, true, (51343/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [71, 70, 21], ⟨129, true, (33039/100000)⟩⟩, ⟨.polynomial 0, [12, 67, 65], ⟨345, true, (40071/125000)⟩⟩, ⟨.polynomial 40, [66, 29, 15], ⟨145, true, (13169/40000)⟩⟩, ⟨.polynomial 1, [39, 70, 5, 1, 27], ⟨235, true, (211061/1000000)⟩⟩, ⟨.polynomial 2, [6, 72, 77, 73, 49], ⟨234, true, (100093/1000000)⟩⟩, ⟨.polynomial 68, [6, 66, 36, 69, 48], ⟨247, true, (3947/25000)⟩⟩, ⟨.polynomial 5, [4, 33, 75, 70, 50], ⟨347, true, (421/3125)⟩⟩, ⟨.polynomial 7, [14, 71, 12, 73, 53], ⟨57, true, (147431/1000000)⟩⟩]
def state38 : List Endpoint := [⟨57, true, (147431/1000000)⟩, ⟨347, true, (421/3125)⟩, ⟨247, true, (3947/25000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨235, true, (211061/1000000)⟩, ⟨145, true, (13169/40000)⟩, ⟨345, true, (40071/125000)⟩, ⟨129, true, (33039/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [13, 68, 43, 70, 52], ⟨59, true, (7013/62500)⟩⟩, ⟨.polynomial 8, [76, 73, 75, 6, 55], ⟨157, true, (31683/250000)⟩⟩, ⟨.polynomial 9, [8, 70, 77, 72, 54], ⟨359, true, (1687/6250)⟩⟩, ⟨.polynomial 10, [91, 71, 86, 78, 36], ⟨15, true, (50391/500000)⟩⟩, ⟨.polynomial 42, [14, 46, 11, 81, 61], ⟨139, true, (45681/200000)⟩⟩, ⟨.polynomial 12, [85, 73, 12, 10, 61], ⟨149, true, (183399/1000000)⟩⟩, ⟨.polynomial 13, [12, 90, 11, 93, 81, 91, 38], ⟨56, true, (75343/500000)⟩⟩, ⟨.polynomial 63, [30, 94, 45, 91, 2, 24, 25], ⟨69, true, (107483/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (107483/1000000)⟩, ⟨56, true, (75343/500000)⟩, ⟨149, true, (183399/1000000)⟩, ⟨139, true, (45681/200000)⟩, ⟨15, true, (50391/500000)⟩, ⟨359, true, (1687/6250)⟩, ⟨157, true, (31683/250000)⟩, ⟨59, true, (7013/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 70, [53, 97, 19, 32, 94, 48, 71], ⟨268, true, (4393/40000)⟩⟩, ⟨.polynomial 43, [15, 88, 14, 33, 86, 49, 40], ⟨246, true, (95613/500000)⟩⟩, ⟨.polynomial 15, [15, 88, 78, 0, 80, 89, 60], ⟨256, true, (3501/25000)⟩⟩, ⟨.polynomial 45, [24, 6, 81, 99, 10, 88, 42], ⟨49, true, (15683/50000)⟩⟩, ⟨.polynomial 64, [21, 7, 82, 22, 48, 89, 43], ⟨249, true, (2663/6250)⟩⟩, ⟨.polynomial 69, [83, 27, 12, 14, 1, 87, 75], ⟨379, true, (229407/1000000)⟩⟩, ⟨.polynomial 47, [29, 49, 10, 15, 102, 86, 45], ⟨47, true, (140779/1000000)⟩⟩, ⟨.polynomial 49, [23, 84, 83, 17, 22, 87, 62], ⟨259, true, (272807/1000000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (272807/1000000)⟩, ⟨47, true, (140779/1000000)⟩, ⟨379, true, (229407/1000000)⟩, ⟨249, true, (2663/6250)⟩, ⟨49, true, (15683/50000)⟩, ⟨256, true, (3501/25000)⟩, ⟨246, true, (95613/500000)⟩, ⟨268, true, (4393/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨259, true, (272807/1000000)⟩, ⟨47, true, (140779/1000000)⟩, ⟨379, true, (229407/1000000)⟩, ⟨249, true, (2663/6250)⟩, ⟨256, true, (3501/25000)⟩, ⟨246, true, (95613/500000)⟩, ⟨268, true, (4393/40000)⟩, ⟨69, true, (107483/1000000)⟩, ⟨56, true, (75343/500000)⟩, ⟨149, true, (183399/1000000)⟩, ⟨15, true, (50391/500000)⟩, ⟨359, true, (1687/6250)⟩, ⟨157, true, (31683/250000)⟩, ⟨57, true, (147431/1000000)⟩, ⟨347, true, (421/3125)⟩, ⟨247, true, (3947/25000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨235, true, (211061/1000000)⟩, ⟨129, true, (33039/100000)⟩, ⟨125, true, (404291/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨58, true, (542651/1000000)⟩, ⟨48, true, (90287/250000)⟩, ⟨37, true, (51077/125000)⟩, ⟨237, true, (155403/1000000)⟩, ⟨568, true, (74929/250000)⟩, ⟨356, true, (54099/200000)⟩, ⟨156, true, (859/5000)⟩, ⟨135, false, (680213/1000000)⟩, ⟨134, false, (335499/500000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 30, 36, 42, 44, 46, 47, 48, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [19, 53, 52, 15, 18, 56, 39], ⟨147, true, (55119/500000)⟩⟩, ⟨.polynomial 50, [17, 13, 65, 59, 21, 57, 30], ⟨257, true, (126911/1000000)⟩⟩, ⟨.polynomial 65, [32, 70, 23, 59, 72, 29, 49], ⟨168, true, (97027/1000000)⟩⟩, ⟨.polynomial 66, [74, 11, 29], ⟨35, true, (514181/1000000)⟩⟩, ⟨.polynomial 23, [5, 17, 60], ⟨45, true, (38121/100000)⟩⟩, ⟨.polynomial 67, [13, 71, 30], ⟨58, true, (271701/500000)⟩⟩, ⟨.polynomial 51, [21, 4, 62], ⟨245, true, (377791/1000000)⟩⟩, ⟨.polynomial 52, [11, 70, 34], ⟨125, true, (10121/25000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (10121/25000)⟩, ⟨245, true, (377791/1000000)⟩, ⟨58, true, (271701/500000)⟩, ⟨45, true, (38121/100000)⟩, ⟨35, true, (514181/1000000)⟩, ⟨168, true, (97027/1000000)⟩, ⟨257, true, (126911/1000000)⟩, ⟨147, true, (55119/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [48, 26, 41], ⟨259, false, (376049/500000)⟩⟩, ⟨.polynomial 72, [72, 15, 6], ⟨128, true, (74963/250000)⟩⟩, ⟨.polynomial 25, [24, 68, 66], ⟨345, true, (4009/12500)⟩⟩, ⟨.polynomial 53, [39, 22, 44], ⟨139, false, (659293/1000000)⟩⟩, ⟨.polynomial 26, [68, 11, 24], ⟨145, true, (32997/100000)⟩⟩, ⟨.polynomial 56, [6, 47], ⟨258, true, (71459/250000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (67003/100000)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (8491/12500)⟩⟩]
def state42 : List Endpoint := [⟨135, false, (8491/12500)⟩, ⟨134, false, (67003/100000)⟩, ⟨258, true, (71459/250000)⟩, ⟨145, true, (32997/100000)⟩, ⟨139, false, (659293/1000000)⟩, ⟨345, true, (4009/12500)⟩, ⟨128, true, (74963/250000)⟩, ⟨259, false, (376049/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [66, 21, 85, 89, 26, 8, 3], ⟨156, true, (86327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 21, 25, 90, 84, 35, 69], ⟨169, true, (72421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 80, 25, 91, 14, 35, 29], ⟨356, true, (271751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 81, 26, 92, 42, 43, 21], ⟨367, true, (42053/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 82, 27, 93, 33, 18, 71], ⟨567, true, (108697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [69, 83, 28, 94, 15, 7, 52], ⟨568, true, (30067/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 3, 30, 93, 44, 82, 77], ⟨468, true, (176137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [68, 1, 89, 31, 69, 57], ⟨456, false, (135243/250000)⟩⟩]
def state43 : List Endpoint := [⟨456, false, (135243/250000)⟩, ⟨468, true, (176137/1000000)⟩, ⟨568, true, (30067/100000)⟩, ⟨567, true, (108697/1000000)⟩, ⟨367, true, (42053/200000)⟩, ⟨356, true, (271751/1000000)⟩, ⟨169, true, (72421/500000)⟩, ⟨156, true, (86327/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 21, 90, 92, 98, 44, 89], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [68, 82, 88, 0, 40, 39, 24], ⟨467, true, (120401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [68, 82, 24, 41, 44, 35, 78], ⟨179, true, (141623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [65, 83, 85, 41, 23, 22], ⟨57, true, (9251/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [66, 84, 86, 42, 87, 15], ⟨157, true, (15857/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [66, 0, 28, 85, 45, 46, 49], ⟨237, true, (4867/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [67, 1, 29, 86, 19, 91], ⟨347, true, (67577/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [7, 10, 5, 87, 16, 15, 88], ⟨137, false, (544657/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, false, (544657/1000000)⟩, ⟨347, true, (67577/500000)⟩, ⟨237, true, (4867/31250)⟩, ⟨157, true, (15857/125000)⟩, ⟨57, true, (9251/62500)⟩, ⟨179, true, (141623/1000000)⟩, ⟨467, true, (120401/1000000)⟩, ⟨236, true, (119209/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨137, false, (544657/1000000)⟩, ⟨347, true, (67577/500000)⟩, ⟨237, true, (4867/31250)⟩, ⟨157, true, (15857/125000)⟩, ⟨57, true, (9251/62500)⟩, ⟨179, true, (141623/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (176137/1000000)⟩, ⟨568, true, (30067/100000)⟩, ⟨367, true, (42053/200000)⟩, ⟨356, true, (271751/1000000)⟩, ⟨169, true, (72421/500000)⟩, ⟨156, true, (86327/500000)⟩, ⟨135, false, (8491/12500)⟩, ⟨134, false, (67003/100000)⟩, ⟨145, true, (32997/100000)⟩, ⟨139, false, (659293/1000000)⟩, ⟨128, true, (74963/250000)⟩, ⟨259, false, (376049/500000)⟩, ⟨245, true, (377791/1000000)⟩, ⟨257, true, (126911/1000000)⟩, ⟨147, true, (55119/500000)⟩, ⟨259, true, (272807/1000000)⟩, ⟨47, true, (140779/1000000)⟩, ⟨379, true, (229407/1000000)⟩, ⟨249, true, (2663/6250)⟩, ⟨256, true, (3501/25000)⟩, ⟨69, true, (107483/1000000)⟩, ⟨56, true, (75343/500000)⟩, ⟨149, true, (183399/1000000)⟩, ⟨15, true, (50391/500000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [38, 51, 53, 56, 69, 28, 27], ⟨67, true, (53637/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [39, 52, 54, 57, 20, 26], ⟨247, true, (79497/500000)⟩⟩, ⟨.polynomial 73, [17, 38], ⟨158, true, (71387/250000)⟩⟩, ⟨.polynomial 57, [74, 31, 13], ⟨35, true, (515437/1000000)⟩⟩, ⟨.polynomial 34, [75, 3, 13], ⟨37, true, (410539/1000000)⟩⟩, ⟨.polynomial 35, [28, 9, 61], ⟨45, true, (76359/200000)⟩⟩, ⟨.polynomial 36, [75, 72, 13], ⟨48, true, (362137/1000000)⟩⟩, ⟨.polynomial 58, [35, 73, 15], ⟨58, true, (136089/250000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (136089/250000)⟩, ⟨48, true, (362137/1000000)⟩, ⟨45, true, (76359/200000)⟩, ⟨37, true, (410539/1000000)⟩, ⟨35, true, (515437/1000000)⟩, ⟨158, true, (71387/250000)⟩, ⟨247, true, (79497/500000)⟩, ⟨67, true, (53637/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [14, 71, 65], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 59, [7, 29, 65], ⟨245, true, (75781/200000)⟩⟩, ⟨.polynomial 38, [36, 73, 22], ⟨125, true, (202847/500000)⟩⟩, ⟨.polynomial 39, [74, 73, 22], ⟨129, true, (165421/500000)⟩⟩, ⟨.polynomial 0, [13, 70, 68], ⟨345, true, (160577/500000)⟩⟩, ⟨.polynomial 40, [69, 34, 16], ⟨145, true, (165047/500000)⟩⟩, ⟨.polynomial 1, [45, 73, 5, 1, 28], ⟨235, true, (105817/500000)⟩⟩, ⟨.polynomial 68, [5, 68, 40, 71, 53], ⟨247, true, (79607/500000)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (79607/500000)⟩, ⟨235, true, (105817/500000)⟩, ⟨145, true, (165047/500000)⟩, ⟨345, true, (160577/500000)⟩, ⟨129, true, (165421/500000)⟩, ⟨125, true, (202847/500000)⟩, ⟨245, true, (75781/200000)⟩, ⟨123, true, (305209/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 5, [3, 37, 77, 72, 55], ⟨347, true, (135239/1000000)⟩⟩, ⟨.polynomial 7, [13, 73, 11, 75, 57], ⟨57, true, (927/6250)⟩⟩, ⟨.polynomial 41, [12, 70, 48, 72, 57], ⟨59, true, (56547/500000)⟩⟩, ⟨.polynomial 8, [78, 75, 77, 5, 59], ⟨157, true, (31719/250000)⟩⟩, ⟨.polynomial 9, [7, 72, 79, 74, 59], ⟨359, true, (4219/15625)⟩⟩, ⟨.polynomial 10, [93, 73, 88, 80, 37], ⟨15, true, (101057/1000000)⟩⟩, ⟨.polynomial 42, [13, 51, 10, 83, 64], ⟨139, true, (22897/100000)⟩⟩, ⟨.polynomial 12, [87, 75, 11, 9, 64], ⟨149, true, (91961/500000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (91961/500000)⟩, ⟨139, true, (22897/100000)⟩, ⟨15, true, (101057/1000000)⟩, ⟨359, true, (4219/15625)⟩, ⟨157, true, (31719/250000)⟩, ⟨59, true, (56547/500000)⟩, ⟨57, true, (927/6250)⟩, ⟨347, true, (135239/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 74, [41, 76, 12, 21, 65], ⟨189, true, (146801/1000000)⟩⟩, ⟨.polynomial 13, [12, 93, 11, 96, 84, 94, 39], ⟨56, true, (75553/500000)⟩⟩, ⟨.polynomial 63, [31, 97, 50, 94, 3, 25, 26], ⟨69, true, (2169/20000)⟩⟩, ⟨.polynomial 70, [59, 100, 19, 33, 97, 53, 74], ⟨268, true, (22023/200000)⟩⟩, ⟨.polynomial 43, [15, 91, 14, 34, 89, 54, 41], ⟨246, true, (48019/250000)⟩⟩, ⟨.polynomial 15, [15, 91, 81, 0, 83, 92, 66], ⟨256, true, (140341/1000000)⟩⟩, ⟨.polynomial 75, [47, 9, 5, 15, 18, 62, 43], ⟨289, true, (131169/500000)⟩⟩, ⟨.polynomial 45, [25, 8, 85, 103, 12, 92, 44], ⟨49, true, (316113/1000000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (316113/1000000)⟩, ⟨289, true, (131169/500000)⟩, ⟨256, true, (140341/1000000)⟩, ⟨246, true, (48019/250000)⟩, ⟨268, true, (22023/200000)⟩, ⟨69, true, (2169/20000)⟩, ⟨56, true, (75553/500000)⟩, ⟨189, true, (146801/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [22, 9, 86, 23, 54, 93, 45], ⟨249, true, (343/800)⟩⟩, ⟨.polynomial 69, [87, 28, 14, 16, 1, 91, 79], ⟨379, true, (230773/1000000)⟩⟩, ⟨.polynomial 47, [30, 55, 12, 17, 106, 90, 47], ⟨47, true, (28393/200000)⟩⟩, ⟨.polynomial 49, [24, 88, 87, 19, 23, 91, 69], ⟨259, true, (136891/500000)⟩⟩, ⟨.polynomial 49, [25, 89, 88, 20, 24, 92, 54], ⟨147, true, (110763/1000000)⟩⟩, ⟨.polynomial 50, [68, 17, 101, 95, 28, 93, 51], ⟨257, true, (31779/250000)⟩⟩, ⟨.polynomial 65, [70, 106, 30, 95, 108, 50, 85], ⟨168, true, (48649/500000)⟩⟩, ⟨.polynomial 66, [110, 13, 49], ⟨35, true, (515857/1000000)⟩⟩]
def state49 : List Endpoint := [⟨35, true, (515857/1000000)⟩, ⟨168, true, (48649/500000)⟩, ⟨257, true, (31779/250000)⟩, ⟨147, true, (110763/1000000)⟩, ⟨259, true, (136891/500000)⟩, ⟨47, true, (28393/200000)⟩, ⟨379, true, (230773/1000000)⟩, ⟨249, true, (343/800)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨35, true, (515857/1000000)⟩, ⟨168, true, (48649/500000)⟩, ⟨257, true, (31779/250000)⟩, ⟨147, true, (110763/1000000)⟩, ⟨259, true, (136891/500000)⟩, ⟨47, true, (28393/200000)⟩, ⟨379, true, (230773/1000000)⟩, ⟨249, true, (343/800)⟩, ⟨289, true, (131169/500000)⟩, ⟨256, true, (140341/1000000)⟩, ⟨246, true, (48019/250000)⟩, ⟨268, true, (22023/200000)⟩, ⟨69, true, (2169/20000)⟩, ⟨56, true, (75553/500000)⟩, ⟨149, true, (91961/500000)⟩, ⟨15, true, (101057/1000000)⟩, ⟨359, true, (4219/15625)⟩, ⟨157, true, (31719/250000)⟩, ⟨57, true, (927/6250)⟩, ⟨347, true, (135239/1000000)⟩, ⟨247, true, (79607/500000)⟩, ⟨235, true, (105817/500000)⟩, ⟨129, true, (165421/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (362137/1000000)⟩, ⟨37, true, (410539/1000000)⟩, ⟨237, true, (4867/31250)⟩, ⟨236, true, (119209/1000000)⟩, ⟨568, true, (30067/100000)⟩, ⟨156, true, (86327/500000)⟩, ⟨135, false, (8491/12500)⟩, ⟨234, true, (100093/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 28, 31, 33, 35, 42, 46, 48, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 23, [5, 18, 56], ⟨45, true, (76657/200000)⟩⟩, ⟨.polynomial 67, [14, 67, 29], ⟨58, true, (68097/125000)⟩⟩, ⟨.polynomial 51, [22, 4, 58], ⟨245, true, (37933/100000)⟩⟩, ⟨.polynomial 52, [12, 66, 32], ⟨125, true, (81199/200000)⟩⟩, ⟨.polynomial 71, [45, 26, 39], ⟨259, false, (375823/500000)⟩⟩, ⟨.polynomial 72, [68, 16, 6], ⟨128, true, (300413/1000000)⟩⟩, ⟨.polynomial 25, [25, 64, 62], ⟨345, true, (321239/1000000)⟩⟩, ⟨.polynomial 53, [37, 23, 42], ⟨139, false, (82283/125000)⟩⟩]
def state50 : List Endpoint := [⟨139, false, (82283/125000)⟩, ⟨345, true, (321239/1000000)⟩, ⟨128, true, (300413/1000000)⟩, ⟨259, false, (375823/500000)⟩, ⟨125, true, (81199/200000)⟩, ⟨245, true, (37933/100000)⟩, ⟨58, true, (68097/125000)⟩, ⟨45, true, (76657/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 26, [64, 11, 25], ⟨145, true, (330639/1000000)⟩⟩, ⟨.polynomial 56, [6, 45], ⟨258, true, (287/1000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (669361/1000000)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (678761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 22, 81, 85, 27, 8, 3], ⟨156, true, (173101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 22, 26, 86, 80, 35, 65], ⟨169, true, (72543/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 76, 26, 87, 14, 35, 30], ⟨356, true, (272429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 77, 27, 88, 40, 41, 21], ⟨367, true, (211043/1000000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (211043/1000000)⟩, ⟨356, true, (272429/1000000)⟩, ⟨169, true, (72543/500000)⟩, ⟨156, true, (173101/1000000)⟩, ⟨135, false, (678761/1000000)⟩, ⟨134, false, (669361/1000000)⟩, ⟨258, true, (287/1000)⟩, ⟨145, true, (330639/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 78, 28, 89, 34, 18, 67], ⟨567, true, (21789/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [65, 79, 29, 90, 15, 7, 50], ⟨568, true, (60241/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 3, 31, 89, 42, 78, 73], ⟨468, true, (44163/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [64, 1, 85, 32, 65, 55], ⟨456, false, (540761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [64, 77, 83, 47, 40, 39, 23], ⟨467, true, (121039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [64, 77, 23, 41, 43, 35, 73], ⟨179, true, (141807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [62, 78, 80, 41, 22, 21], ⟨57, true, (37159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [63, 79, 81, 42, 82, 14], ⟨157, true, (63483/500000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (63483/500000)⟩, ⟨57, true, (37159/250000)⟩, ⟨179, true, (141807/1000000)⟩, ⟨467, true, (121039/1000000)⟩, ⟨456, false, (540761/1000000)⟩, ⟨468, true, (44163/250000)⟩, ⟨568, true, (60241/200000)⟩, ⟨567, true, (21789/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 0, 27, 80, 55, 45, 47], ⟨237, true, (155961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [64, 1, 28, 81, 18, 86], ⟨347, true, (27111/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [6, 9, 5, 82, 15, 14, 83], ⟨137, false, (27207/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [65, 78, 80, 83, 96, 40, 39], ⟨67, true, (26887/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [66, 79, 81, 84, 25, 35], ⟨247, true, (79913/500000)⟩⟩, ⟨.polynomial 73, [20, 65], ⟨158, true, (286127/1000000)⟩⟩, ⟨.polynomial 57, [101, 43, 15], ⟨35, true, (103307/200000)⟩⟩, ⟨.polynomial 34, [102, 3, 15], ⟨37, true, (411591/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (411591/1000000)⟩, ⟨35, true, (103307/200000)⟩, ⟨158, true, (286127/1000000)⟩, ⟨247, true, (79913/500000)⟩, ⟨67, true, (26887/250000)⟩, ⟨137, false, (27207/50000)⟩, ⟨347, true, (27111/200000)⟩, ⟨237, true, (155961/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 35, [37, 9, 88], ⟨45, true, (383601/1000000)⟩⟩, ⟨.polynomial 36, [102, 99, 14], ⟨48, true, (90663/250000)⟩⟩, ⟨.polynomial 58, [47, 100, 16], ⟨58, true, (545311/1000000)⟩⟩, ⟨.polynomial 59, [6, 37, 91], ⟨245, true, (189971/500000)⟩⟩, ⟨.polynomial 38, [45, 99, 23], ⟨125, true, (203221/500000)⟩⟩, ⟨.polynomial 39, [100, 99, 23], ⟨129, true, (165543/500000)⟩⟩, ⟨.polynomial 0, [12, 96, 94], ⟨345, true, (64311/200000)⟩⟩, ⟨.polynomial 40, [95, 42, 15], ⟨145, true, (330729/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (330729/1000000)⟩, ⟨345, true, (64311/200000)⟩, ⟨129, true, (165543/500000)⟩, ⟨125, true, (203221/500000)⟩, ⟨245, true, (189971/500000)⟩, ⟨58, true, (545311/1000000)⟩, ⟨48, true, (90663/250000)⟩, ⟨45, true, (383601/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨145, true, (330729/1000000)⟩, ⟨345, true, (64311/200000)⟩, ⟨129, true, (165543/500000)⟩, ⟨125, true, (203221/500000)⟩, ⟨245, true, (189971/500000)⟩, ⟨58, true, (545311/1000000)⟩, ⟨48, true, (90663/250000)⟩, ⟨45, true, (383601/1000000)⟩, ⟨37, true, (411591/1000000)⟩, ⟨35, true, (103307/200000)⟩, ⟨158, true, (286127/1000000)⟩, ⟨67, true, (26887/250000)⟩, ⟨137, false, (27207/50000)⟩, ⟨237, true, (155961/1000000)⟩, ⟨179, true, (141807/1000000)⟩, ⟨568, true, (60241/200000)⟩, ⟨356, true, (272429/1000000)⟩, ⟨156, true, (173101/1000000)⟩, ⟨135, false, (678761/1000000)⟩, ⟨134, false, (669361/1000000)⟩, ⟨139, false, (82283/125000)⟩, ⟨128, true, (300413/1000000)⟩, ⟨259, false, (375823/500000)⟩, ⟨147, true, (110763/1000000)⟩, ⟨259, true, (136891/500000)⟩, ⟨379, true, (230773/1000000)⟩, ⟨249, true, (343/800)⟩, ⟨289, true, (131169/500000)⟩, ⟨256, true, (140341/1000000)⟩, ⟨149, true, (91961/500000)⟩, ⟨15, true, (101057/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨147, false, (152137/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 22, 25, 27, 28, 29, 32, 34, 35, 43, 44, 46, 47, 48, 49, 54, 55, 63, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 1, [33, 61, 31, 1, 19], ⟨235, true, (53007/250000)⟩⟩, ⟨.polynomial 68, [5, 56, 27, 59, 41], ⟨247, true, (39987/250000)⟩⟩, ⟨.polynomial 5, [3, 25, 65, 60, 43], ⟨347, true, (135617/1000000)⟩⟩, ⟨.polynomial 7, [12, 61, 10, 63, 45], ⟨57, true, (93/625)⟩⟩, ⟨.polynomial 41, [11, 58, 34, 60, 45], ⟨59, true, (113529/1000000)⟩⟩, ⟨.polynomial 8, [66, 63, 65, 5, 47], ⟨157, true, (126981/1000000)⟩⟩, ⟨.polynomial 9, [7, 60, 67, 62, 47], ⟨359, true, (270083/1000000)⟩⟩, ⟨.polynomial 10, [81, 61, 76, 68, 27], ⟨15, true, (20243/200000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (20243/200000)⟩, ⟨359, true, (270083/1000000)⟩, ⟨157, true, (126981/1000000)⟩, ⟨59, true, (113529/1000000)⟩, ⟨57, true, (93/625)⟩, ⟨347, true, (135617/1000000)⟩, ⟨247, true, (39987/250000)⟩, ⟨235, true, (53007/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 42, [39, 37, 10, 71, 52], ⟨139, true, (114637/500000)⟩⟩, ⟨.polynomial 12, [75, 63, 11, 9, 52], ⟨149, true, (184271/1000000)⟩⟩, ⟨.polynomial 74, [31, 64, 12, 20, 53], ⟨189, true, (73589/500000)⟩⟩, ⟨.polynomial 13, [12, 81, 11, 84, 72, 82, 30], ⟨56, true, (151401/1000000)⟩⟩, ⟨.polynomial 63, [26, 85, 37, 82, 3, 23, 24], ⟨69, true, (108993/1000000)⟩⟩, ⟨.polynomial 70, [47, 88, 18, 45, 85, 41, 62], ⟨268, true, (110277/1000000)⟩⟩, ⟨.polynomial 43, [15, 79, 14, 46, 77, 42, 32], ⟨246, true, (192583/1000000)⟩⟩, ⟨.polynomial 15, [15, 79, 69, 0, 71, 80, 54], ⟨256, true, (140541/1000000)⟩⟩]
def state56 : List Endpoint := [⟨256, true, (140541/1000000)⟩, ⟨246, true, (192583/1000000)⟩, ⟨268, true, (110277/1000000)⟩, ⟨69, true, (108993/1000000)⟩, ⟨56, true, (151401/1000000)⟩, ⟨189, true, (73589/500000)⟩, ⟨149, true, (184271/1000000)⟩, ⟨139, true, (114637/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 18, [87, 43, 84, 42, 22, 80, 66], ⟨468, true, (176673/1000000)⟩⟩, ⟨.polynomial 75, [38, 10, 6, 16, 19, 51, 35], ⟨289, true, (131533/500000)⟩⟩, ⟨.polynomial 45, [25, 9, 74, 92, 13, 81, 36], ⟨49, true, (317417/1000000)⟩⟩, ⟨.polynomial 64, [23, 10, 75, 50, 43, 82, 37], ⟨249, true, (215113/500000)⟩⟩, ⟨.polynomial 69, [76, 28, 15, 17, 1, 80, 68], ⟨379, true, (231521/1000000)⟩⟩, ⟨.polynomial 47, [30, 44, 13, 18, 95, 79, 39], ⟨47, true, (7137/50000)⟩⟩, ⟨.polynomial 49, [25, 77, 76, 20, 24, 80, 58], ⟨259, true, (274309/1000000)⟩⟩, ⟨.polynomial 49, [26, 78, 77, 21, 25, 81, 45], ⟨147, true, (111043/1000000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (111043/1000000)⟩, ⟨259, true, (274309/1000000)⟩, ⟨47, true, (7137/50000)⟩, ⟨379, true, (231521/1000000)⟩, ⟨249, true, (215113/500000)⟩, ⟨49, true, (317417/1000000)⟩, ⟨289, true, (131533/500000)⟩, ⟨468, true, (176673/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 50, [57, 18, 90, 84, 55, 82, 43], ⟨257, true, (127259/1000000)⟩⟩, ⟨.polynomial 65, [59, 95, 30, 84, 97, 42, 74], ⟨168, true, (97447/1000000)⟩⟩, ⟨.polynomial 66, [99, 14, 42], ⟨35, true, (51683/100000)⟩⟩, ⟨.polynomial 23, [5, 23, 85], ⟨45, true, (19227/50000)⟩⟩, ⟨.polynomial 24, [99, 96, 11], ⟨48, true, (362673/1000000)⟩⟩, ⟨.polynomial 67, [17, 97, 44], ⟨58, true, (272803/500000)⟩⟩, ⟨.polynomial 51, [28, 5, 88], ⟨245, true, (380207/1000000)⟩⟩, ⟨.polynomial 52, [15, 96, 48], ⟨125, true, (203321/500000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (203321/500000)⟩, ⟨245, true, (380207/1000000)⟩, ⟨58, true, (272803/500000)⟩, ⟨48, true, (362673/1000000)⟩, ⟨45, true, (19227/50000)⟩, ⟨35, true, (51683/100000)⟩, ⟨168, true, (97447/1000000)⟩, ⟨257, true, (127259/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨125, true, (203321/500000)⟩, ⟨245, true, (380207/1000000)⟩, ⟨58, true, (272803/500000)⟩, ⟨48, true, (362673/1000000)⟩, ⟨45, true, (19227/50000)⟩, ⟨35, true, (51683/100000)⟩, ⟨168, true, (97447/1000000)⟩, ⟨257, true, (127259/1000000)⟩, ⟨147, true, (111043/1000000)⟩, ⟨259, true, (274309/1000000)⟩, ⟨47, true, (7137/50000)⟩, ⟨379, true, (231521/1000000)⟩, ⟨249, true, (215113/500000)⟩, ⟨289, true, (131533/500000)⟩, ⟨256, true, (140541/1000000)⟩, ⟨246, true, (192583/1000000)⟩, ⟨268, true, (110277/1000000)⟩, ⟨69, true, (108993/1000000)⟩, ⟨56, true, (151401/1000000)⟩, ⟨149, true, (184271/1000000)⟩, ⟨15, true, (20243/200000)⟩, ⟨359, true, (270083/1000000)⟩, ⟨157, true, (126981/1000000)⟩, ⟨57, true, (93/625)⟩, ⟨347, true, (135617/1000000)⟩, ⟨247, true, (39987/250000)⟩, ⟨235, true, (53007/250000)⟩, ⟨129, true, (165543/500000)⟩, ⟨37, true, (411591/1000000)⟩, ⟨237, true, (155961/1000000)⟩, ⟨135, false, (678761/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 34, 40, 45, 50, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 71, [42, 27, 36], ⟨259, false, (375701/500000)⟩⟩, ⟨.polynomial 72, [65, 17, 7], ⟨128, true, (75181/250000)⟩⟩, ⟨.polynomial 25, [26, 61, 59], ⟨345, true, (321617/1000000)⟩⟩, ⟨.polynomial 53, [33, 24, 39], ⟨139, false, (328839/500000)⟩⟩, ⟨.polynomial 26, [61, 12, 26], ⟨145, true, (20689/62500)⟩⟩, ⟨.polynomial 56, [6, 42], ⟨258, true, (287663/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (41811/62500)⟩⟩, ⟨.polynomial 29, [4], ⟨135, false, (678383/1000000)⟩⟩]
def state59 : List Endpoint := [⟨135, false, (678383/1000000)⟩, ⟨134, false, (41811/62500)⟩, ⟨258, true, (287663/1000000)⟩, ⟨145, true, (20689/62500)⟩, ⟨139, false, (328839/500000)⟩, ⟨345, true, (321617/1000000)⟩, ⟨128, true, (75181/250000)⟩, ⟨259, false, (375701/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [59, 23, 78, 81, 28, 8, 3], ⟨156, true, (34671/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [59, 23, 27, 82, 77, 36, 62], ⟨169, true, (145241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 73, 27, 83, 15, 36, 31], ⟨356, true, (54573/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 74, 28, 84, 39, 40, 22], ⟨367, true, (211489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 75, 29, 85, 35, 19, 64], ⟨567, true, (109087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [62, 76, 30, 86, 15, 7, 48], ⟨568, true, (301519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 3, 32, 85, 17, 75, 70], ⟨468, true, (176953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [61, 1, 82, 33, 62, 52], ⟨456, false, (135153/250000)⟩⟩]
def state60 : List Endpoint := [⟨456, false, (135153/250000)⟩, ⟨468, true, (176953/1000000)⟩, ⟨568, true, (301519/1000000)⟩, ⟨567, true, (109087/1000000)⟩, ⟨367, true, (211489/1000000)⟩, ⟨356, true, (54573/200000)⟩, ⟨169, true, (145241/1000000)⟩, ⟨156, true, (34671/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [61, 74, 80, 48, 41, 40, 24], ⟨467, true, (121397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 74, 24, 42, 44, 36, 70], ⟨179, true, (141923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [59, 75, 77, 42, 23, 22], ⟨57, true, (37251/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 76, 78, 43, 79, 14], ⟨157, true, (12703/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [60, 0, 28, 77, 17, 82], ⟨347, true, (13579/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [5, 8, 4, 78, 14, 13, 79], ⟨137, false, (271893/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 74, 76, 79, 92, 40, 39], ⟨67, true, (53857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [62, 75, 77, 80, 24, 35], ⟨247, true, (40073/250000)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (40073/250000)⟩, ⟨67, true, (53857/500000)⟩, ⟨137, false, (271893/500000)⟩, ⟨347, true, (13579/100000)⟩, ⟨157, true, (12703/100000)⟩, ⟨57, true, (37251/250000)⟩, ⟨179, true, (141923/1000000)⟩, ⟨467, true, (121397/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 73, [19, 61], ⟨158, true, (14323/50000)⟩⟩, ⟨.polynomial 57, [96, 43, 14], ⟨35, true, (258633/500000)⟩⟩, ⟨.polynomial 34, [97, 3, 14], ⟨37, true, (412203/1000000)⟩⟩, ⟨.polynomial 35, [37, 8, 84], ⟨45, true, (48093/125000)⟩⟩, ⟨.polynomial 36, [98, 95, 13], ⟨48, true, (362953/1000000)⟩⟩, ⟨.polynomial 59, [5, 36, 86], ⟨245, true, (380551/1000000)⟩⟩, ⟨.polynomial 38, [44, 94, 21], ⟨125, true, (25431/62500)⟩⟩, ⟨.polynomial 39, [95, 94, 21], ⟨129, true, (331241/1000000)⟩⟩]
def state62 : List Endpoint := [⟨129, true, (331241/1000000)⟩, ⟨125, true, (25431/62500)⟩, ⟨245, true, (380551/1000000)⟩, ⟨48, true, (362953/1000000)⟩, ⟨45, true, (48093/125000)⟩, ⟨37, true, (412203/1000000)⟩, ⟨35, true, (258633/500000)⟩, ⟨158, true, (14323/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨129, true, (331241/1000000)⟩, ⟨125, true, (25431/62500)⟩, ⟨245, true, (380551/1000000)⟩, ⟨48, true, (362953/1000000)⟩, ⟨45, true, (48093/125000)⟩, ⟨37, true, (412203/1000000)⟩, ⟨35, true, (258633/500000)⟩, ⟨158, true, (14323/50000)⟩, ⟨67, true, (53857/500000)⟩, ⟨137, false, (271893/500000)⟩, ⟨347, true, (13579/100000)⟩, ⟨157, true, (12703/100000)⟩, ⟨179, true, (141923/1000000)⟩, ⟨568, true, (301519/1000000)⟩, ⟨356, true, (54573/200000)⟩, ⟨156, true, (34671/200000)⟩, ⟨135, false, (678383/1000000)⟩, ⟨134, false, (41811/62500)⟩, ⟨139, false, (328839/500000)⟩, ⟨128, true, (75181/250000)⟩, ⟨259, false, (375701/500000)⟩, ⟨147, true, (111043/1000000)⟩, ⟨259, true, (274309/1000000)⟩, ⟨379, true, (231521/1000000)⟩, ⟨249, true, (215113/500000)⟩, ⟨289, true, (131533/500000)⟩, ⟨256, true, (140541/1000000)⟩, ⟨149, true, (184271/1000000)⟩, ⟨15, true, (20243/200000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨589, true, (241439/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 18, 21, 23, 24, 25, 28, 30, 31, 40, 41, 43, 44, 45, 46, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 0, [10, 57, 55], ⟨345, true, (32179/100000)⟩⟩, ⟨.polynomial 40, [56, 22, 12], ⟨145, true, (331073/1000000)⟩⟩, ⟨.polynomial 1, [33, 60, 31, 1, 19], ⟨235, true, (106129/500000)⟩⟩, ⟨.polynomial 68, [5, 55, 27, 58, 40], ⟨247, true, (4009/25000)⟩⟩, ⟨.polynomial 5, [3, 25, 64, 59, 42], ⟨347, true, (8489/62500)⟩⟩, ⟨.polynomial 7, [11, 60, 9, 62, 44], ⟨57, true, (14911/100000)⟩⟩, ⟨.polynomial 41, [10, 57, 34, 59, 44], ⟨59, true, (28449/250000)⟩⟩, ⟨.polynomial 8, [65, 62, 64, 5, 46], ⟨157, true, (63519/500000)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (63519/500000)⟩, ⟨59, true, (28449/250000)⟩, ⟨57, true, (14911/100000)⟩, ⟨347, true, (8489/62500)⟩, ⟨247, true, (4009/25000)⟩, ⟨235, true, (106129/500000)⟩, ⟨145, true, (331073/1000000)⟩, ⟨345, true, (32179/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 9, [7, 59, 66, 61, 46], ⟨359, true, (135061/500000)⟩⟩, ⟨.polynomial 10, [79, 60, 75, 67, 27], ⟨15, true, (50653/500000)⟩⟩, ⟨.polynomial 42, [39, 37, 10, 70, 51], ⟨139, true, (229473/1000000)⟩⟩, ⟨.polynomial 12, [74, 62, 11, 9, 51], ⟨149, true, (184469/1000000)⟩⟩, ⟨.polynomial 74, [31, 63, 12, 19, 52], ⟨189, true, (73699/500000)⟩⟩, ⟨.polynomial 13, [12, 80, 11, 82, 71, 81, 30], ⟨56, true, (151569/1000000)⟩⟩, ⟨.polynomial 63, [26, 83, 37, 81, 3, 22, 23], ⟨69, true, (109321/1000000)⟩⟩, ⟨.polynomial 43, [14, 77, 13, 45, 75, 41, 31], ⟨246, true, (12057/62500)⟩⟩]
def state64 : List Endpoint := [⟨246, true, (12057/62500)⟩, ⟨69, true, (109321/1000000)⟩, ⟨56, true, (151569/1000000)⟩, ⟨189, true, (73699/500000)⟩, ⟨149, true, (184469/1000000)⟩, ⟨139, true, (229473/1000000)⟩, ⟨15, true, (50653/500000)⟩, ⟨359, true, (135061/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 15, [14, 77, 67, 0, 69, 78, 52], ⟨256, true, (140659/1000000)⟩⟩, ⟨.polynomial 18, [85, 42, 82, 41, 20, 78, 64], ⟨468, true, (177093/1000000)⟩⟩, ⟨.polynomial 75, [37, 9, 5, 15, 18, 50, 34], ⟨289, true, (131759/500000)⟩⟩, ⟨.polynomial 45, [23, 8, 72, 89, 12, 79, 35], ⟨49, true, (63653/200000)⟩⟩, ⟨.polynomial 64, [22, 9, 73, 49, 42, 80, 36], ⟨249, true, (431123/1000000)⟩⟩, ⟨.polynomial 69, [74, 26, 14, 16, 1, 78, 66], ⟨379, true, (23197/100000)⟩⟩, ⟨.polynomial 49, [23, 74, 73, 18, 22, 77, 42], ⟨147, true, (22241/200000)⟩⟩, ⟨.polynomial 50, [54, 15, 86, 80, 52, 78, 40], ⟨257, true, (127341/1000000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (127341/1000000)⟩, ⟨147, true, (22241/200000)⟩, ⟨379, true, (23197/100000)⟩, ⟨249, true, (431123/1000000)⟩, ⟨49, true, (63653/200000)⟩, ⟨289, true, (131759/500000)⟩, ⟨468, true, (177093/1000000)⟩, ⟨256, true, (140659/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨257, true, (127341/1000000)⟩, ⟨147, true, (22241/200000)⟩, ⟨379, true, (23197/100000)⟩, ⟨249, true, (431123/1000000)⟩, ⟨289, true, (131759/500000)⟩, ⟨468, true, (177093/1000000)⟩, ⟨256, true, (140659/1000000)⟩, ⟨246, true, (12057/62500)⟩, ⟨69, true, (109321/1000000)⟩, ⟨56, true, (151569/1000000)⟩, ⟨149, true, (184469/1000000)⟩, ⟨15, true, (50653/500000)⟩, ⟨359, true, (135061/500000)⟩, ⟨157, true, (63519/500000)⟩, ⟨57, true, (14911/100000)⟩, ⟨347, true, (8489/62500)⟩, ⟨247, true, (4009/25000)⟩, ⟨235, true, (106129/500000)⟩, ⟨129, true, (331241/1000000)⟩, ⟨568, true, (301519/1000000)⟩, ⟨356, true, (54573/200000)⟩, ⟨156, true, (34671/200000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨589, true, (241439/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 24, 37, 38, 39, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 66, [58, 9, 20], ⟨35, true, (258717/500000)⟩⟩, ⟨.polynomial 24, [58, 55, 6], ⟨48, true, (363093/1000000)⟩⟩, ⟨.polynomial 67, [11, 56, 21], ⟨58, true, (68261/125000)⟩⟩, ⟨.polynomial 51, [19, 3, 48], ⟨245, true, (380701/1000000)⟩⟩, ⟨.polynomial 52, [10, 56, 25], ⟨125, true, (203507/500000)⟩⟩, ⟨.polynomial 71, [35, 23, 30], ⟨259, false, (751247/1000000)⟩⟩, ⟨.polynomial 25, [21, 53, 51], ⟨345, true, (10057/31250)⟩⟩, ⟨.polynomial 26, [52, 8, 20], ⟨145, true, (331243/1000000)⟩⟩]
def state66 : List Endpoint := [⟨145, true, (331243/1000000)⟩, ⟨345, true, (10057/31250)⟩, ⟨259, false, (751247/1000000)⟩, ⟨125, true, (203507/500000)⟩, ⟨245, true, (380701/1000000)⟩, ⟨58, true, (68261/125000)⟩, ⟨48, true, (363093/1000000)⟩, ⟨35, true, (258717/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [4, 34], ⟨258, true, (288037/1000000)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (668757/1000000)⟩⟩, ⟨.polynomial 29, [3], ⟨135, false, (21193/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [50, 18, 68, 70, 22, 6, 3], ⟨156, true, (173501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [50, 18, 21, 71, 67, 30, 53], ⟨169, true, (145333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 64, 21, 72, 12, 30, 25], ⟨356, true, (136563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [51, 65, 22, 73, 28, 14, 54], ⟨567, true, (4367/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [52, 66, 23, 74, 12, 6, 39], ⟨568, true, (301701/1000000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (301701/1000000)⟩, ⟨567, true, (4367/40000)⟩, ⟨356, true, (136563/500000)⟩, ⟨169, true, (145333/1000000)⟩, ⟨156, true, (173501/1000000)⟩, ⟨135, false, (21193/31250)⟩, ⟨134, false, (668757/1000000)⟩, ⟨258, true, (288037/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 2, 25, 74, 14, 65, 60], ⟨468, true, (44291/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [51, 1, 71, 26, 52, 43], ⟨456, false, (33783/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [51, 64, 70, 41, 34, 33, 19], ⟨467, true, (76/625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [51, 64, 19, 35, 37, 29, 60], ⟨179, true, (141991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 65, 67, 35, 68, 12], ⟨157, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [49, 0, 22, 66, 14, 71], ⟨347, true, (135923/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [4, 7, 3, 67, 12, 11, 68], ⟨137, false, (54359/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [50, 63, 65, 68, 80, 32, 31], ⟨67, true, (26953/250000)⟩⟩]
def state68 : List Endpoint := [⟨67, true, (26953/250000)⟩, ⟨137, false, (54359/100000)⟩, ⟨347, true, (135923/1000000)⟩, ⟨157, true, (63533/500000)⟩, ⟨179, true, (141991/1000000)⟩, ⟨467, true, (76/625)⟩, ⟨456, false, (33783/62500)⟩, ⟨468, true, (44291/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨67, true, (26953/250000)⟩, ⟨137, false, (54359/100000)⟩, ⟨347, true, (135923/1000000)⟩, ⟨157, true, (63533/500000)⟩, ⟨179, true, (141991/1000000)⟩, ⟨468, true, (44291/250000)⟩, ⟨169, true, (145333/1000000)⟩, ⟨156, true, (173501/1000000)⟩, ⟨135, false, (21193/31250)⟩, ⟨259, false, (751247/1000000)⟩, ⟨245, true, (380701/1000000)⟩, ⟨257, true, (127341/1000000)⟩, ⟨147, true, (22241/200000)⟩, ⟨379, true, (23197/100000)⟩, ⟨249, true, (431123/1000000)⟩, ⟨289, true, (131759/500000)⟩, ⟨256, true, (140659/1000000)⟩, ⟨149, true, (184469/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 7, 11, 12, 13, 18, 20, 24, 25, 26, 27, 28, 30, 34, 46, 47, 51, 52, 53, 55, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [20, 26, 28, 30, 10, 14], ⟨247, true, (160567/1000000)⟩⟩, ⟨.polynomial 36, [43, 40, 6], ⟨48, true, (90791/250000)⟩⟩, ⟨.polynomial 59, [1, 13, 32], ⟨245, true, (95227/250000)⟩⟩, ⟨.polynomial 38, [19, 40, 10], ⟨125, true, (10179/25000)⟩⟩, ⟨.polynomial 39, [41, 40, 10], ⟨129, true, (331333/1000000)⟩⟩, ⟨.polynomial 0, [7, 37, 35], ⟨345, true, (321923/1000000)⟩⟩, ⟨.polynomial 40, [36, 18, 9], ⟨145, true, (331271/1000000)⟩⟩, ⟨.polynomial 68, [4, 35, 21, 37, 27], ⟨247, true, (5019/31250)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (5019/31250)⟩, ⟨145, true, (331271/1000000)⟩, ⟨345, true, (321923/1000000)⟩, ⟨129, true, (331333/1000000)⟩, ⟨125, true, (10179/25000)⟩, ⟨245, true, (95227/250000)⟩, ⟨48, true, (90791/250000)⟩, ⟨247, true, (160567/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 5, [2, 20, 43, 38, 29], ⟨347, true, (135943/1000000)⟩⟩, ⟨.polynomial 8, [42, 39, 41, 2, 31], ⟨157, true, (127071/1000000)⟩⟩, ⟨.polynomial 9, [4, 37, 43, 39, 31], ⟨359, true, (4221/15625)⟩⟩, ⟨.polynomial 42, [29, 28, 6, 46, 34], ⟨139, true, (229587/1000000)⟩⟩, ⟨.polynomial 63, [16, 55, 25, 53, 0, 12, 13], ⟨69, true, (109513/1000000)⟩⟩, ⟨.polynomial 43, [7, 50, 6, 32, 48, 29, 21], ⟨246, true, (1931/10000)⟩⟩, ⟨.polynomial 18, [56, 29, 53, 28, 12, 50, 39], ⟨468, true, (35471/200000)⟩⟩, ⟨.polynomial 49, [11, 43, 42, 7, 10, 45, 24], ⟨147, true, (111303/1000000)⟩⟩]
def state70 : List Endpoint := [⟨147, true, (111303/1000000)⟩, ⟨468, true, (35471/200000)⟩, ⟨246, true, (1931/10000)⟩, ⟨69, true, (109513/1000000)⟩, ⟨139, true, (229587/1000000)⟩, ⟨359, true, (4221/15625)⟩, ⟨157, true, (127071/1000000)⟩, ⟨347, true, (135943/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨147, true, (111303/1000000)⟩, ⟨468, true, (35471/200000)⟩, ⟨246, true, (1931/10000)⟩, ⟨69, true, (109513/1000000)⟩, ⟨359, true, (4221/15625)⟩, ⟨157, true, (127071/1000000)⟩, ⟨347, true, (135943/1000000)⟩, ⟨129, true, (331333/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 5, 6, 7, 11, 34, 40, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 76, [25, 24, 2], ⟨24, true, (3791/10000)⟩⟩, ⟨.polynomial 77, [26, 4, 19], ⟨29, true, (295513/1000000)⟩⟩, ⟨.polynomial 24, [26, 23, 3], ⟨48, true, (72671/200000)⟩⟩, ⟨.polynomial 25, [9, 19, 17], ⟨345, true, (321943/1000000)⟩⟩, ⟨.polynomial 26, [18, 4, 9], ⟨145, true, (165687/500000)⟩⟩, ⟨.polynomial 28, [0], ⟨134, false, (334313/500000)⟩⟩, ⟨.polynomial 29, [2], ⟨135, false, (678057/1000000)⟩⟩]
def state71 : List Endpoint := [⟨135, false, (678057/1000000)⟩, ⟨134, false, (334313/500000)⟩, ⟨145, true, (165687/500000)⟩, ⟨345, true, (321943/1000000)⟩, ⟨48, true, (72671/200000)⟩, ⟨29, true, (295513/1000000)⟩, ⟨24, true, (3791/10000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-72671/200000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-331333/1000000),[])]
def factor2 : Polynomial := [((678057/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((334313/500000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((678057/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((721/1000),[]), (1,[3, 12])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-35471/200000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-111303/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6]), (-1,[1])]
def factor18 : Polynomial := [(1,[7]), (-1,[0])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def terms : SignedPoly := earSupportTerms (4,5,9,1,0) true (323761/250000)
end CoordinateRelation21
def factor21 : Polynomial := [((-151261/250000),[5]), ((151261/250000),[0]), ((-323761/250000),[0, 4]), ((323761/250000),[4, 5])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-3791/10000),[])]
def factor24 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-295513/1000000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-4221/15625),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (72671/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((72671/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (331333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((331333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (321943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((321943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (334313/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((334313/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (678057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((678057/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨468, true, (35471/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((35471/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨147, true, (111303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((111303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := ear_support_clause hs 4 5 9 1 0 true (2641/5000) (3049/10000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,9) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    have hU := hb (⟨45, false, (69/100)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((69/100):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (3791/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((3791/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (295513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((295513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨359, true, (4221/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((4221/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((139839/500000),(250869/500000)), ((51113/200000),(101913/250000)), ((543417/1000000),(334423/500000)), ((14953/31250),(542387/1000000)), ((678797/1000000),(151851/200000)), ((17567/31250),(729873/1000000)), ((97873/500000),(1443/5000)), ((8203/31250),(42047/100000)), ((179723/250000),(191977/250000)), ((359609/500000),(102041/125000)), ((392557/500000),1), ((72769/500000),(148177/500000)), ((271887/1000000),(10453/31250)), ((416491/500000),(14726/15625))]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((28537/62500),(659709/1000000)), ((23343/55000),(809819/1000000)), ((529671/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(64149/100000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(25657/50000)), ((156451/1000000),(40067/100000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(28537/62500)⟩, ⟨0,11,false,(25657/50000)⟩, ⟨1,12,true,(156451/1000000)⟩, ⟨2,4,false,(854657/1000000)⟩, ⟨3,3,false,(396007/500000)⟩, ⟨4,4,false,(809819/1000000)⟩, ⟨5,3,false,(659709/1000000)⟩, ⟨5,12,false,(40067/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((28537/62500),(659709/1000000)), ((23343/55000),(809819/1000000)), ((529671/1000000),(857661/1000000)), ((31669/250000),(101913/250000)), ((43301/200000),(627603/1000000)), ((188057/500000),(220/251)), ((14423/25000),(220/251)), ((702049/1000000),1), ((31/251),(114341/250000)), ((156451/1000000),(40067/100000)), ((5883/8000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(857661/1000000)⟩, ⟨6,13,true,(5883/8000)⟩, ⟨7,11,false,(114341/250000)⟩, ⟨8,6,true,(31669/250000)⟩, ⟨9,6,false,(546801/1000000)⟩, ⟨9,7,false,(627603/1000000)⟩, ⟨10,9,true,(14423/25000)⟩, ⟨11,6,false,(101913/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(50657/100000)), ((31669/250000),(101913/250000)), ((529671/1000000),(826559/1000000)), ((28537/62500),(659709/1000000)), ((28537/62500),(809819/1000000)), ((529671/1000000),(857661/1000000)), ((31669/250000),(101913/250000)), ((43301/200000),(50657/100000)), ((530417/1000000),(220/251)), ((607657/1000000),(220/251)), ((702049/1000000),1), ((31/251),(114341/250000)), ((156451/1000000),(40067/100000)), ((5883/8000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(530417/1000000)⟩, ⟨13,9,true,(607657/1000000)⟩, ⟨14,7,false,(50657/100000)⟩, ⟨15,2,false,(826559/1000000)⟩, ⟨16,1,true,(31669/250000)⟩, ⟨17,1,false,(101913/250000)⟩, ⟨18,0,false,(50657/100000)⟩, ⟨19,4,true,(28537/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((37197/200000),(50657/100000)), ((37511/200000),(101913/250000)), ((270879/500000),(826559/1000000)), ((14953/31250),(659709/1000000)), ((467199/1000000),(809819/1000000)), ((17567/31250),(857661/1000000)), ((31669/250000),(101913/250000)), ((43301/200000),(50657/100000)), ((530417/1000000),(220/251)), ((607657/1000000),(220/251)), ((702049/1000000),1), ((31/251),(148177/500000)), ((156451/1000000),(40067/100000)), ((5883/8000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(270879/500000)⟩, ⟨20,5,true,(17567/31250)⟩, ⟨21,4,true,(467199/1000000)⟩, ⟨22,0,true,(132879/1000000)⟩, ⟨23,0,true,(37197/200000)⟩, ⟨24,1,true,(37511/200000)⟩, ⟨0,3,true,(14953/31250)⟩, ⟨0,11,false,(148177/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((37197/200000),(50657/100000)), ((37511/200000),(101913/250000)), ((543417/1000000),(819127/1000000)), ((14953/31250),(659709/1000000)), ((469279/1000000),(782929/1000000)), ((17567/31250),(857661/1000000)), ((31669/250000),(101913/250000)), ((43301/200000),(50657/100000)), ((530417/1000000),(220/251)), ((607657/1000000),(220/251)), ((392557/500000),1), ((72769/500000),(148177/500000)), ((271887/1000000),(40067/100000)), ((49503/62500),1)]
def cutGroup4 : List Cut := [⟨25,11,true,(72769/500000)⟩, ⟨26,2,true,(543417/1000000)⟩, ⟨1,12,true,(271887/1000000)⟩, ⟨1,13,true,(49503/62500)⟩, ⟨27,2,false,(819127/1000000)⟩, ⟨27,10,true,(392557/500000)⟩, ⟨28,4,true,(469279/1000000)⟩, ⟨4,4,false,(782929/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((37197/200000),(250869/500000)), ((37511/200000),(101913/250000)), ((543417/1000000),(819127/1000000)), ((14953/31250),(542387/1000000)), ((678797/1000000),(782929/1000000)), ((17567/31250),(729873/1000000)), ((170991/1000000),(101913/250000)), ((43301/200000),(50657/100000)), ((530417/1000000),(220/251)), ((607657/1000000),(220/251)), ((392557/500000),1), ((72769/500000),(148177/500000)), ((271887/1000000),(10453/31250)), ((416491/500000),(14726/15625))]
def cutGroup5 : List Cut := [⟨5,3,false,(542387/1000000)⟩, ⟨5,4,true,(678797/1000000)⟩, ⟨5,12,false,(10453/31250)⟩, ⟨5,13,false,(14726/15625)⟩, ⟨6,5,false,(729873/1000000)⟩, ⟨6,13,true,(416491/500000)⟩, ⟨8,0,false,(250869/500000)⟩, ⟨8,6,true,(170991/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((37197/200000),(250869/500000)), ((51113/200000),(101913/250000)), ((543417/1000000),(819127/1000000)), ((14953/31250),(542387/1000000)), ((678797/1000000),(782929/1000000)), ((17567/31250),(729873/1000000)), ((97873/500000),(1443/5000)), ((8203/31250),(463979/1000000)), ((530417/1000000),(191977/250000)), ((609213/1000000),(102041/125000)), ((392557/500000),1), ((72769/500000),(148177/500000)), ((271887/1000000),(10453/31250)), ((416491/500000),(14726/15625))]
def cutGroup6 : List Cut := [⟨9,7,false,(463979/1000000)⟩, ⟨29,8,false,(191977/250000)⟩, ⟨30,9,false,(102041/125000)⟩, ⟨10,9,true,(609213/1000000)⟩, ⟨31,7,true,(8203/31250)⟩, ⟨32,6,true,(97873/500000)⟩, ⟨11,1,true,(51113/200000)⟩, ⟨11,6,false,(1443/5000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨12,2,false,(334423/500000)⟩, ⟨12,4,false,(151851/200000)⟩, ⟨12,8,true,(179723/250000)⟩, ⟨13,9,true,(359609/500000)⟩, ⟨14,0,true,(139839/500000)⟩, ⟨14,7,false,(42047/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor33.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor33 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact coordinate_false p hbox hs hstate71


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmmp
