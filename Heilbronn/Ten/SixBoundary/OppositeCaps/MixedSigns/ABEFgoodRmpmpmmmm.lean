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

/-! The scalar contradiction of the AB/EF route Rmpmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 21, 19], ⟨157, false, (376583/1000000)⟩⟩, ⟨.polynomial 1, [1, 20, 18], ⟨179, false, (344911/1000000)⟩⟩, ⟨.polynomial 2, [44, 27, 43, 31, 6], ⟨235, true, (135221/1000000)⟩⟩, ⟨.polynomial 3, [41, 20, 39, 22, 3], ⟨247, true, (26383/200000)⟩⟩, ⟨.polynomial 4, [32, 21, 30, 23, 4], ⟨347, true, (25099/200000)⟩⟩, ⟨.polynomial 5, [30, 26, 29, 27, 10], ⟨157, true, (11843/100000)⟩⟩, ⟨.polynomial 6, [31, 21, 30, 22, 5], ⟨359, true, (13099/100000)⟩⟩, ⟨.polynomial 7, [58, 25, 52, 35, 9], ⟨14, true, (171769/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (171769/1000000)⟩, ⟨359, true, (13099/100000)⟩, ⟨157, true, (11843/100000)⟩, ⟨347, true, (25099/200000)⟩, ⟨247, true, (26383/200000)⟩, ⟨235, true, (135221/1000000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨157, false, (376583/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 26, 40, 36, 16], ⟨139, true, (45609/200000)⟩⟩, ⟨.polynomial 9, [41, 24, 39, 25, 7], ⟨259, true, (6269/62500)⟩⟩, ⟨.polynomial 10, [44, 57, 41, 2, 42, 59, 23], ⟨169, true, (2459/25000)⟩⟩, ⟨.polynomial 11, [40, 57, 33, 61, 36, 60, 15], ⟨56, true, (52809/500000)⟩⟩, ⟨.polynomial 12, [40, 43, 30, 52, 38, 46, 14], ⟨246, true, (33541/250000)⟩⟩, ⟨.polynomial 13, [31, 52, 4, 50, 39, 46, 17], ⟨289, true, (142609/1000000)⟩⟩, ⟨.polynomial 14, [63, 0, 58, 50, 62, 45, 26], ⟨468, true, (58733/500000)⟩⟩, ⟨.polynomial 15, [34, 8, 32, 40, 33, 39, 20], ⟨179, true, (35021/250000)⟩⟩]
def state1 : List Endpoint := [⟨179, true, (35021/250000)⟩, ⟨468, true, (58733/500000)⟩, ⟨289, true, (142609/1000000)⟩, ⟨246, true, (33541/250000)⟩, ⟨56, true, (52809/500000)⟩, ⟨169, true, (2459/25000)⟩, ⟨259, true, (6269/62500)⟩, ⟨139, true, (45609/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 34, 31, 54, 6, 35, 17], ⟨279, true, (14107/100000)⟩⟩, ⟨.polynomial 17, [41, 35, 32, 45, 10, 36, 18], ⟨379, true, (35021/250000)⟩⟩, ⟨.polynomial 18, [67, 62, 3], ⟨48, true, (151733/500000)⟩⟩, ⟨.polynomial 19, [15, 2, 36], ⟨249, true, (73197/200000)⟩⟩, ⟨.polynomial 20, [54, 51, 9], ⟨129, true, (7109/25000)⟩⟩, ⟨.polynomial 21, [16, 3, 38], ⟨349, true, (358579/1000000)⟩⟩, ⟨.polynomial 22, [43, 41, 16], ⟨145, true, (30443/100000)⟩⟩, ⟨.polynomial 23, [42, 40, 7], ⟨149, true, (81521/250000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (81521/250000)⟩, ⟨145, true, (30443/100000)⟩, ⟨349, true, (358579/1000000)⟩, ⟨129, true, (7109/25000)⟩, ⟨249, true, (73197/200000)⟩, ⟨48, true, (151733/500000)⟩, ⟨379, true, (35021/250000)⟩, ⟨279, true, (14107/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 37], ⟨248, true, (49391/500000)⟩⟩, ⟨.polynomial 25, [66, 31], ⟨239, true, (3863/31250)⟩⟩, ⟨.polynomial 26, [3], ⟨134, false, (69557/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [40, 14, 76, 80, 72, 6, 3], ⟨169, true, (150207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [40, 59, 71, 81, 80, 25, 21], ⟨356, true, (188693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 0, 17, 79, 10, 56, 49], ⟨468, true, (138309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 44, 74, 76, 85, 71, 69], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [36, 52, 55, 26, 5, 11, 21], ⟨279, true, (148077/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (148077/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨468, true, (138309/1000000)⟩, ⟨356, true, (188693/1000000)⟩, ⟨169, true, (150207/1000000)⟩, ⟨134, false, (69557/100000)⟩, ⟨239, true, (3863/31250)⟩, ⟨248, true, (49391/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (148077/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨468, true, (138309/1000000)⟩, ⟨169, true, (150207/1000000)⟩, ⟨134, false, (69557/100000)⟩, ⟨248, true, (49391/500000)⟩, ⟨149, true, (81521/250000)⟩, ⟨145, true, (30443/100000)⟩, ⟨349, true, (358579/1000000)⟩, ⟨249, true, (73197/200000)⟩, ⟨379, true, (35021/250000)⟩, ⟨139, true, (45609/200000)⟩, ⟨347, true, (25099/200000)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 23, 27, 30, 32, 33, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 53, 55, 56, 57, 59, 60, 63, 65, 66, 70, 71, 76, 77, 78, 81, 82, 83, 85, 86, 87] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [18, 30, 32, 12, 33, 7], ⟨157, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [19, 31, 33, 13, 12, 7, 28], ⟨179, true, (30771/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [16, 0, 30, 31, 41, 11], ⟨247, true, (9197/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [17, 1, 31, 32, 38, 11], ⟨347, true, (27887/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [18, 2, 32, 33, 19, 31], ⟨157, false, (87299/250000)⟩⟩, ⟨.polynomial 27, [49, 46, 7], ⟨48, true, (324309/1000000)⟩⟩, ⟨.polynomial 28, [7, 44, 37], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 29, [4, 7, 35], ⟨249, true, (388229/1000000)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (388229/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (324309/1000000)⟩, ⟨157, false, (87299/250000)⟩, ⟨347, true, (27887/200000)⟩, ⟨247, true, (9197/62500)⟩, ⟨179, true, (30771/200000)⟩, ⟨157, true, (61317/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 30, [46, 44, 11], ⟨129, true, (336207/1000000)⟩⟩, ⟨.polynomial 31, [5, 19, 37], ⟨349, true, (372519/1000000)⟩⟩, ⟨.polynomial 0, [40, 39, 9], ⟨145, true, (154317/500000)⟩⟩, ⟨.polynomial 1, [40, 39, 9], ⟨149, true, (67971/200000)⟩⟩, ⟨.polynomial 32, [5, 46, 52, 47, 29], ⟨234, true, (12457/125000)⟩⟩, ⟨.polynomial 33, [0, 24, 6, 3, 17], ⟨239, true, (48599/250000)⟩⟩, ⟨.polynomial 3, [53, 42, 6, 43, 28], ⟨247, true, (151049/1000000)⟩⟩, ⟨.polynomial 4, [50, 43, 5, 44, 29], ⟨347, true, (141877/1000000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (141877/1000000)⟩, ⟨247, true, (151049/1000000)⟩, ⟨239, true, (48599/250000)⟩, ⟨234, true, (12457/125000)⟩, ⟨149, true, (67971/200000)⟩, ⟨145, true, (154317/500000)⟩, ⟨349, true, (372519/1000000)⟩, ⟨129, true, (336207/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [49, 46, 48, 5, 34], ⟨157, true, (123329/1000000)⟩⟩, ⟨.polynomial 6, [50, 43, 49, 44, 12], ⟨359, true, (8829/62500)⟩⟩, ⟨.polynomial 8, [11, 6, 9, 53, 38], ⟨139, true, (284873/1000000)⟩⟩, ⟨.polynomial 9, [10, 45, 19, 46, 32], ⟨259, true, (130579/1000000)⟩⟩, ⟨.polynomial 12, [55, 56, 8, 21, 10, 58, 36], ⟨246, true, (83143/500000)⟩⟩, ⟨.polynomial 13, [9, 61, 2, 26, 11, 58, 25], ⟨289, true, (235317/1000000)⟩⟩, ⟨.polynomial 14, [66, 0, 63, 14, 16, 58, 45], ⟨468, true, (3973/25000)⟩⟩, ⟨.polynomial 17, [55, 11, 49, 58, 5, 52, 38], ⟨379, true, (75921/500000)⟩⟩]
def state6 : List Endpoint := [⟨379, true, (75921/500000)⟩, ⟨468, true, (3973/25000)⟩, ⟨289, true, (235317/1000000)⟩, ⟨246, true, (83143/500000)⟩, ⟨259, true, (130579/1000000)⟩, ⟨139, true, (284873/1000000)⟩, ⟨359, true, (8829/62500)⟩, ⟨157, true, (123329/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [11, 7, 63, 56, 17, 54, 28], ⟨257, true, (30357/250000)⟩⟩, ⟨.polynomial 35, [64, 51, 13, 0, 16, 55, 44], ⟨157, true, (2079/15625)⟩⟩, ⟨.polynomial 36, [13, 24, 65, 2, 19, 54, 30], ⟨279, true, (82953/500000)⟩⟩, ⟨.polynomial 18, [71, 68, 4], ⟨48, true, (8623/25000)⟩⟩, ⟨.polynomial 19, [13, 1, 56], ⟨249, true, (81991/200000)⟩⟩, ⟨.polynomial 21, [13, 5, 57], ⟨349, true, (386719/1000000)⟩⟩, ⟨.polynomial 22, [60, 59, 4], ⟨145, true, (19941/62500)⟩⟩, ⟨.polynomial 24, [3, 55], ⟨248, true, (28069/250000)⟩⟩]
def state7 : List Endpoint := [⟨248, true, (28069/250000)⟩, ⟨145, true, (19941/62500)⟩, ⟨349, true, (386719/1000000)⟩, ⟨249, true, (81991/200000)⟩, ⟨48, true, (8623/25000)⟩, ⟨279, true, (82953/500000)⟩, ⟨157, true, (2079/15625)⟩, ⟨257, true, (30357/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 26, [1], ⟨134, false, (42559/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [57, 12, 77, 80, 75, 24, 21], ⟨169, true, (159051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 59, 75, 77, 83, 27, 74], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [56, 65, 10, 20, 26, 23, 62], ⟨179, true, (84611/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 66, 68, 20, 22, 7, 16], ⟨279, true, (187311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [51, 1, 65, 66, 76, 8], ⟨247, true, (77427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [52, 2, 66, 67, 73, 8], ⟨347, true, (36091/250000)⟩⟩, ⟨.polynomial 28, [4, 77, 70], ⟨123, true, (304809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (304809/1000000)⟩, ⟨347, true, (36091/250000)⟩, ⟨247, true, (77427/500000)⟩, ⟨279, true, (187311/1000000)⟩, ⟨179, true, (84611/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨169, true, (159051/1000000)⟩, ⟨134, false, (42559/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨123, true, (304809/1000000)⟩, ⟨347, true, (36091/250000)⟩, ⟨247, true, (77427/500000)⟩, ⟨279, true, (187311/1000000)⟩, ⟨179, true, (84611/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨169, true, (159051/1000000)⟩, ⟨134, false, (42559/62500)⟩, ⟨248, true, (28069/250000)⟩, ⟨48, true, (8623/25000)⟩, ⟨157, true, (2079/15625)⟩, ⟨379, true, (75921/500000)⟩, ⟨139, true, (284873/1000000)⟩, ⟨359, true, (8829/62500)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 16, 21, 22, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [2, 3, 29], ⟨249, true, (87033/200000)⟩⟩, ⟨.polynomial 30, [40, 38, 7], ⟨129, true, (345051/1000000)⟩⟩, ⟨.polynomial 31, [3, 13, 31], ⟨349, true, (194603/500000)⟩⟩, ⟨.polynomial 1, [33, 32, 7], ⟨149, true, (177611/500000)⟩⟩, ⟨.polynomial 32, [4, 39, 45, 40, 22], ⟨234, true, (100039/1000000)⟩⟩, ⟨.polynomial 33, [0, 17, 5, 2, 12], ⟨239, true, (21607/100000)⟩⟩, ⟨.polynomial 3, [46, 35, 5, 36, 21], ⟨247, true, (159271/1000000)⟩⟩, ⟨.polynomial 4, [43, 36, 4, 37, 22], ⟨347, true, (181/1250)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (181/1250)⟩, ⟨247, true, (159271/1000000)⟩, ⟨239, true, (21607/100000)⟩, ⟨234, true, (100039/1000000)⟩, ⟨149, true, (177611/500000)⟩, ⟨349, true, (194603/500000)⟩, ⟨129, true, (345051/1000000)⟩, ⟨249, true, (87033/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [8, 4, 6, 44, 29], ⟨139, true, (29573/100000)⟩⟩, ⟨.polynomial 9, [7, 36, 12, 37, 23], ⟨259, true, (143543/1000000)⟩⟩, ⟨.polynomial 12, [46, 47, 6, 15, 7, 49, 27], ⟨246, true, (172579/1000000)⟩⟩, ⟨.polynomial 13, [7, 52, 2, 19, 8, 49, 18], ⟨289, true, (128371/500000)⟩⟩, ⟨.polynomial 14, [57, 0, 54, 11, 21, 49, 36], ⟨468, true, (86919/500000)⟩⟩, ⟨.polynomial 17, [46, 9, 40, 49, 26, 43, 29], ⟨379, true, (77191/500000)⟩⟩, ⟨.polynomial 34, [9, 24, 54, 47, 14, 45, 21], ⟨257, true, (62961/500000)⟩⟩, ⟨.polynomial 35, [55, 42, 11, 0, 13, 46, 35], ⟨157, true, (27589/200000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (27589/200000)⟩, ⟨257, true, (62961/500000)⟩, ⟨379, true, (77191/500000)⟩, ⟨468, true, (86919/500000)⟩, ⟨289, true, (128371/500000)⟩, ⟨246, true, (172579/1000000)⟩, ⟨259, true, (143543/1000000)⟩, ⟨139, true, (29573/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [61, 58, 3], ⟨48, true, (179919/500000)⟩⟩, ⟨.polynomial 19, [10, 20, 46], ⟨249, true, (219791/500000)⟩⟩, ⟨.polynomial 21, [10, 4, 47], ⟨349, true, (196091/500000)⟩⟩, ⟨.polynomial 22, [50, 49, 3], ⟨145, true, (64789/200000)⟩⟩, ⟨.polynomial 24, [3, 45], ⟨248, true, (29283/250000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (135211/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [47, 11, 67, 70, 65, 20, 18], ⟨169, true, (32463/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 49, 65, 67, 73, 23, 64], ⟨236, true, (2979/25000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨169, true, (32463/200000)⟩, ⟨134, false, (135211/200000)⟩, ⟨248, true, (29283/250000)⟩, ⟨145, true, (64789/200000)⟩, ⟨349, true, (196091/500000)⟩, ⟨249, true, (219791/500000)⟩, ⟨48, true, (179919/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [46, 55, 9, 17, 22, 20, 52], ⟨179, true, (87413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 56, 58, 17, 19, 7, 15], ⟨279, true, (20447/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [41, 1, 55, 56, 66, 8], ⟨247, true, (40011/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [42, 2, 56, 57, 63, 8], ⟨347, true, (145321/1000000)⟩⟩, ⟨.polynomial 28, [4, 67, 60], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 29, [2, 3, 58], ⟨249, true, (228757/500000)⟩⟩, ⟨.polynomial 30, [69, 67, 7], ⟨129, true, (69663/200000)⟩⟩, ⟨.polynomial 31, [3, 17, 60], ⟨349, true, (392703/1000000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (392703/1000000)⟩, ⟨129, true, (69663/200000)⟩, ⟨249, true, (228757/500000)⟩, ⟨123, true, (7629/25000)⟩, ⟨347, true, (145321/1000000)⟩, ⟨247, true, (40011/250000)⟩, ⟨279, true, (20447/100000)⟩, ⟨179, true, (87413/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨349, true, (392703/1000000)⟩, ⟨129, true, (69663/200000)⟩, ⟨249, true, (228757/500000)⟩, ⟨123, true, (7629/25000)⟩, ⟨279, true, (20447/100000)⟩, ⟨179, true, (87413/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨134, false, (135211/200000)⟩, ⟨248, true, (29283/250000)⟩, ⟨48, true, (179919/500000)⟩, ⟨157, true, (27589/200000)⟩, ⟨139, true, (29573/100000)⟩, ⟨359, true, (8829/62500)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 6, 7, 8, 10, 11, 15, 16, 23, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [29, 28, 5], ⟨149, true, (180413/500000)⟩⟩, ⟨.polynomial 32, [4, 35, 41, 36, 18], ⟨234, true, (50043/500000)⟩⟩, ⟨.polynomial 33, [0, 13, 5, 2, 9], ⟨239, true, (2763/12500)⟩⟩, ⟨.polynomial 3, [42, 31, 5, 32, 17], ⟨247, true, (32637/200000)⟩⟩, ⟨.polynomial 4, [39, 32, 4, 33, 18], ⟨347, true, (36353/250000)⟩⟩, ⟨.polynomial 8, [8, 4, 6, 40, 25], ⟨139, true, (74863/250000)⟩⟩, ⟨.polynomial 9, [7, 32, 10, 33, 19], ⟨259, true, (2981/20000)⟩⟩, ⟨.polynomial 12, [42, 43, 6, 13, 7, 45, 23], ⟨246, true, (87099/500000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (87099/500000)⟩, ⟨259, true, (2981/20000)⟩, ⟨139, true, (74863/250000)⟩, ⟨347, true, (36353/250000)⟩, ⟨247, true, (32637/200000)⟩, ⟨239, true, (2763/12500)⟩, ⟨234, true, (50043/500000)⟩, ⟨149, true, (180413/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [7, 48, 2, 16, 8, 45, 15], ⟨289, true, (131791/500000)⟩⟩, ⟨.polynomial 14, [53, 0, 50, 11, 18, 45, 32], ⟨468, true, (181233/1000000)⟩⟩, ⟨.polynomial 17, [42, 9, 36, 45, 22, 39, 25], ⟨379, true, (155309/1000000)⟩⟩, ⟨.polynomial 34, [9, 21, 50, 43, 14, 41, 18], ⟨257, true, (63807/500000)⟩⟩, ⟨.polynomial 35, [51, 38, 11, 0, 13, 42, 31], ⟨157, true, (139793/1000000)⟩⟩, ⟨.polynomial 18, [57, 54, 3], ⟨48, true, (367233/1000000)⟩⟩, ⟨.polynomial 19, [10, 18, 42], ⟨249, true, (92131/200000)⟩⟩, ⟨.polynomial 21, [10, 4, 43], ⟨349, true, (393721/1000000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (393721/1000000)⟩, ⟨249, true, (92131/200000)⟩, ⟨48, true, (367233/1000000)⟩, ⟨157, true, (139793/1000000)⟩, ⟨257, true, (63807/500000)⟩, ⟨379, true, (155309/1000000)⟩, ⟨468, true, (181233/1000000)⟩, ⟨289, true, (131791/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [46, 45, 3], ⟨145, true, (325793/1000000)⟩⟩, ⟨.polynomial 24, [3, 41], ⟨248, true, (119539/1000000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (674207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [43, 11, 63, 66, 61, 20, 18], ⟨169, true, (16351/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 45, 61, 63, 69, 23, 60], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [42, 51, 9, 17, 22, 20, 48], ⟨179, true, (35389/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [40, 52, 54, 17, 19, 7, 15], ⟨279, true, (212461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [37, 1, 51, 52, 62, 8], ⟨247, true, (20467/125000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (20467/125000)⟩, ⟨279, true, (212461/1000000)⟩, ⟨179, true, (35389/200000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨169, true, (16351/100000)⟩, ⟨134, false, (674207/1000000)⟩, ⟨248, true, (119539/1000000)⟩, ⟨145, true, (325793/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [38, 2, 52, 53, 59, 8], ⟨347, true, (145591/1000000)⟩⟩, ⟨.polynomial 28, [4, 63, 56], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 29, [2, 3, 54], ⟨249, true, (469197/1000000)⟩⟩, ⟨.polynomial 30, [65, 63, 7], ⟨129, true, (34951/100000)⟩⟩, ⟨.polynomial 31, [3, 17, 56], ⟨349, true, (3939/10000)⟩⟩, ⟨.polynomial 1, [58, 57, 7], ⟨149, true, (72589/200000)⟩⟩, ⟨.polynomial 32, [4, 64, 70, 65, 47], ⟨234, true, (25023/250000)⟩⟩, ⟨.polynomial 33, [0, 25, 5, 2, 12], ⟨239, true, (13923/62500)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (13923/62500)⟩, ⟨234, true, (25023/250000)⟩, ⟨149, true, (72589/200000)⟩, ⟨349, true, (3939/10000)⟩, ⟨129, true, (34951/100000)⟩, ⟨249, true, (469197/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨347, true, (145591/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 3, [71, 60, 5, 61, 46], ⟨247, true, (10327/62500)⟩⟩, ⟨.polynomial 4, [68, 61, 4, 62, 47], ⟨347, true, (72811/500000)⟩⟩, ⟨.polynomial 8, [8, 4, 6, 69, 54], ⟨139, true, (75201/250000)⟩⟩, ⟨.polynomial 9, [7, 61, 12, 62, 48], ⟨259, true, (75763/500000)⟩⟩, ⟨.polynomial 12, [71, 72, 6, 15, 7, 74, 52], ⟨246, true, (43687/250000)⟩⟩, ⟨.polynomial 13, [7, 77, 2, 19, 8, 74, 18], ⟨289, true, (266401/1000000)⟩⟩, ⟨.polynomial 14, [82, 0, 79, 11, 24, 74, 61], ⟨468, true, (23113/125000)⟩⟩, ⟨.polynomial 17, [71, 9, 65, 74, 51, 68, 54], ⟨379, true, (155659/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (155659/1000000)⟩, ⟨468, true, (23113/125000)⟩, ⟨289, true, (266401/1000000)⟩, ⟨246, true, (43687/250000)⟩, ⟨259, true, (75763/500000)⟩, ⟨139, true, (75201/250000)⟩, ⟨347, true, (72811/500000)⟩, ⟨247, true, (10327/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨379, true, (155659/1000000)⟩, ⟨468, true, (23113/125000)⟩, ⟨246, true, (43687/250000)⟩, ⟨259, true, (75763/500000)⟩, ⟨139, true, (75201/250000)⟩, ⟨347, true, (72811/500000)⟩, ⟨247, true, (10327/62500)⟩, ⟨239, true, (13923/62500)⟩, ⟨234, true, (25023/250000)⟩, ⟨149, true, (72589/200000)⟩, ⟨129, true, (34951/100000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨279, true, (212461/1000000)⟩, ⟨134, false, (674207/1000000)⟩, ⟨157, true, (139793/1000000)⟩, ⟨359, true, (8829/62500)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 21, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [8, 14, 42, 35, 11, 33, 13], ⟨257, true, (64123/500000)⟩⟩, ⟨.polynomial 35, [43, 30, 10, 0, 11, 34, 23], ⟨157, true, (14049/100000)⟩⟩, ⟨.polynomial 18, [49, 46, 3], ⟨48, true, (46363/125000)⟩⟩, ⟨.polynomial 19, [9, 15, 34], ⟨249, true, (470693/1000000)⟩⟩, ⟨.polynomial 21, [9, 4, 35], ⟨349, true, (394281/1000000)⟩⟩, ⟨.polynomial 22, [38, 37, 3], ⟨145, true, (32649/100000)⟩⟩, ⟨.polynomial 24, [3, 33], ⟨248, true, (60367/500000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (67351/100000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (67351/100000)⟩, ⟨248, true, (60367/500000)⟩, ⟨145, true, (32649/100000)⟩, ⟨349, true, (394281/1000000)⟩, ⟨249, true, (470693/1000000)⟩, ⟨48, true, (46363/125000)⟩, ⟨157, true, (14049/100000)⟩, ⟨257, true, (64123/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [35, 10, 55, 58, 53, 18, 17], ⟨169, true, (40989/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 37, 53, 55, 61, 20, 52], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [34, 43, 9, 16, 20, 19, 40], ⟨179, true, (88873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [32, 44, 46, 16, 18, 7, 14], ⟨279, true, (3376/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [29, 1, 43, 44, 54, 8], ⟨247, true, (82747/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [30, 2, 44, 45, 51, 8], ⟨347, true, (145689/1000000)⟩⟩, ⟨.polynomial 28, [4, 55, 48], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 29, [2, 3, 46], ⟨249, true, (237279/500000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (237279/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨347, true, (145689/1000000)⟩, ⟨247, true, (82747/500000)⟩, ⟨279, true, (3376/15625)⟩, ⟨179, true, (88873/500000)⟩, ⟨236, true, (14901/125000)⟩, ⟨169, true, (40989/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [57, 55, 7], ⟨129, true, (87489/250000)⟩⟩, ⟨.polynomial 31, [3, 17, 48], ⟨349, true, (98587/250000)⟩⟩, ⟨.polynomial 1, [50, 49, 7], ⟨149, true, (181873/500000)⟩⟩, ⟨.polynomial 32, [4, 56, 62, 57, 39], ⟨234, true, (100093/1000000)⟩⟩, ⟨.polynomial 33, [0, 24, 5, 2, 12], ⟨239, true, (111703/500000)⟩⟩, ⟨.polynomial 3, [63, 52, 5, 53, 38], ⟨247, true, (166171/1000000)⟩⟩, ⟨.polynomial 4, [60, 53, 4, 54, 39], ⟨347, true, (1457/10000)⟩⟩, ⟨.polynomial 8, [8, 4, 6, 61, 46], ⟨139, true, (75327/250000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (75327/250000)⟩, ⟨347, true, (1457/10000)⟩, ⟨247, true, (166171/1000000)⟩, ⟨239, true, (111703/500000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨149, true, (181873/500000)⟩, ⟨349, true, (98587/250000)⟩, ⟨129, true, (87489/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [7, 53, 12, 54, 40], ⟨259, true, (76309/500000)⟩⟩, ⟨.polynomial 12, [63, 64, 6, 15, 7, 66, 44], ⟨246, true, (3499/20000)⟩⟩, ⟨.polynomial 13, [7, 69, 2, 19, 8, 66, 18], ⟨289, true, (267597/1000000)⟩⟩, ⟨.polynomial 14, [74, 0, 71, 11, 24, 66, 53], ⟨468, true, (186619/1000000)⟩⟩, ⟨.polynomial 17, [63, 9, 57, 66, 43, 60, 46], ⟨379, true, (155791/1000000)⟩⟩, ⟨.polynomial 34, [9, 27, 71, 64, 14, 62, 21], ⟨257, true, (128483/1000000)⟩⟩, ⟨.polynomial 35, [72, 59, 11, 0, 13, 63, 52], ⟨157, true, (140753/1000000)⟩⟩, ⟨.polynomial 18, [78, 75, 3], ⟨48, true, (372619/1000000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (372619/1000000)⟩, ⟨157, true, (140753/1000000)⟩, ⟨257, true, (128483/1000000)⟩, ⟨379, true, (155791/1000000)⟩, ⟨468, true, (186619/1000000)⟩, ⟨289, true, (267597/1000000)⟩, ⟨246, true, (3499/20000)⟩, ⟨259, true, (76309/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (372619/1000000)⟩, ⟨157, true, (140753/1000000)⟩, ⟨257, true, (128483/1000000)⟩, ⟨379, true, (155791/1000000)⟩, ⟨246, true, (3499/20000)⟩, ⟨259, true, (76309/500000)⟩, ⟨139, true, (75327/250000)⟩, ⟨347, true, (1457/10000)⟩, ⟨247, true, (166171/1000000)⟩, ⟨239, true, (111703/500000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨149, true, (181873/500000)⟩, ⟨129, true, (87489/250000)⟩, ⟨123, true, (38151/125000)⟩, ⟨279, true, (3376/15625)⟩, ⟨359, true, (8829/62500)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [8, 14, 30], ⟨249, true, (95047/200000)⟩⟩, ⟨.polynomial 21, [8, 4, 31], ⟨349, true, (394491/1000000)⟩⟩, ⟨.polynomial 22, [34, 33, 3], ⟨145, true, (326753/1000000)⟩⟩, ⟨.polynomial 24, [3, 29], ⟨248, true, (30323/250000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (673247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [31, 9, 51, 54, 49, 17, 16], ⟨169, true, (1313/8000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [30, 33, 49, 51, 57, 19, 48], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [30, 39, 9, 15, 19, 18, 36], ⟨179, true, (2782/15625)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (2782/15625)⟩, ⟨236, true, (119209/1000000)⟩, ⟨169, true, (1313/8000)⟩, ⟨134, false, (673247/1000000)⟩, ⟨248, true, (30323/250000)⟩, ⟨145, true, (326753/1000000)⟩, ⟨349, true, (394491/1000000)⟩, ⟨249, true, (95047/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [28, 40, 42, 15, 17, 7, 13], ⟨279, true, (217651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [26, 1, 39, 40, 50, 8], ⟨247, true, (16629/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [27, 2, 40, 41, 47, 8], ⟨347, true, (72863/500000)⟩⟩, ⟨.polynomial 28, [4, 51, 44], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 29, [2, 3, 42], ⟨249, true, (476941/1000000)⟩⟩, ⟨.polynomial 30, [53, 51, 7], ⟨129, true, (2801/8000)⟩⟩, ⟨.polynomial 31, [3, 17, 44], ⟨349, true, (394517/1000000)⟩⟩, ⟨.polynomial 1, [46, 45, 7], ⟨149, true, (22753/62500)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (22753/62500)⟩, ⟨349, true, (394517/1000000)⟩, ⟨129, true, (2801/8000)⟩, ⟨249, true, (476941/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨347, true, (72863/500000)⟩, ⟨247, true, (16629/100000)⟩, ⟨279, true, (217651/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [26, 22, 4, 1, 11], ⟨239, true, (44729/200000)⟩⟩, ⟨.polynomial 3, [58, 47, 4, 48, 34], ⟨247, true, (41647/250000)⟩⟩, ⟨.polynomial 4, [55, 48, 3, 49, 35], ⟨347, true, (14573/100000)⟩⟩, ⟨.polynomial 8, [7, 3, 5, 56, 41], ⟨139, true, (150749/500000)⟩⟩, ⟨.polynomial 9, [6, 48, 11, 49, 36], ⟨259, true, (38273/250000)⟩⟩, ⟨.polynomial 12, [58, 59, 5, 14, 6, 61, 40], ⟨246, true, (7001/40000)⟩⟩, ⟨.polynomial 13, [6, 64, 2, 18, 7, 61, 17], ⟨289, true, (268097/1000000)⟩⟩, ⟨.polynomial 14, [69, 0, 66, 10, 23, 61, 48], ⟨468, true, (18739/100000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (18739/100000)⟩, ⟨289, true, (268097/1000000)⟩, ⟨246, true, (7001/40000)⟩, ⟨259, true, (38273/250000)⟩, ⟨139, true, (150749/500000)⟩, ⟨347, true, (14573/100000)⟩, ⟨247, true, (41647/250000)⟩, ⟨239, true, (44729/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [58, 8, 52, 61, 39, 55, 42], ⟨379, true, (155841/1000000)⟩⟩, ⟨.polynomial 34, [35, 26, 66, 59, 13, 57, 20], ⟨257, true, (32143/250000)⟩⟩, ⟨.polynomial 35, [67, 54, 10, 0, 12, 58, 47], ⟨157, true, (35213/250000)⟩⟩, ⟨.polynomial 18, [73, 70, 3], ⟨48, true, (37339/100000)⟩⟩, ⟨.polynomial 19, [10, 19, 58], ⟨249, true, (477239/1000000)⟩⟩, ⟨.polynomial 21, [10, 4, 59], ⟨349, true, (394571/1000000)⟩⟩, ⟨.polynomial 22, [62, 61, 3], ⟨145, true, (81713/250000)⟩⟩, ⟨.polynomial 24, [3, 57], ⟨248, true, (121543/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (121543/1000000)⟩, ⟨145, true, (81713/250000)⟩, ⟨349, true, (394571/1000000)⟩, ⟨249, true, (477239/1000000)⟩, ⟨48, true, (37339/100000)⟩, ⟨157, true, (35213/250000)⟩, ⟨257, true, (32143/250000)⟩, ⟨379, true, (155841/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [1], ⟨134, false, (168287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [59, 11, 79, 82, 77, 19, 17], ⟨169, true, (41047/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 66, 8, 16, 20, 18, 63], ⟨179, true, (89081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [55, 67, 69, 16, 18, 6, 14], ⟨279, true, (218339/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [53, 1, 66, 67, 77, 7], ⟨247, true, (166641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [54, 2, 67, 68, 74, 7], ⟨347, true, (7287/50000)⟩⟩, ⟨.polynomial 29, [1, 2, 68], ⟨249, true, (23899/50000)⟩⟩, ⟨.polynomial 30, [79, 77, 5], ⟨129, true, (87547/250000)⟩⟩]
def state26 : List Endpoint := [⟨129, true, (87547/250000)⟩, ⟨249, true, (23899/50000)⟩, ⟨347, true, (7287/50000)⟩, ⟨247, true, (166641/1000000)⟩, ⟨279, true, (218339/1000000)⟩, ⟨179, true, (89081/500000)⟩, ⟨169, true, (41047/250000)⟩, ⟨134, false, (168287/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨129, true, (87547/250000)⟩, ⟨249, true, (23899/50000)⟩, ⟨347, true, (7287/50000)⟩, ⟨279, true, (218339/1000000)⟩, ⟨179, true, (89081/500000)⟩, ⟨134, false, (168287/250000)⟩, ⟨248, true, (121543/1000000)⟩, ⟨48, true, (37339/100000)⟩, ⟨157, true, (35213/250000)⟩, ⟨379, true, (155841/1000000)⟩, ⟨139, true, (150749/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨359, true, (8829/62500)⟩, ⟨179, false, (344911/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 5, 7, 8, 12, 13, 15, 20, 28, 33, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [2, 9, 27], ⟨349, true, (394581/1000000)⟩⟩, ⟨.polynomial 1, [29, 28, 5], ⟨149, true, (182081/500000)⟩⟩, ⟨.polynomial 33, [15, 12, 13, 1, 7], ⟨239, true, (27967/125000)⟩⟩, ⟨.polynomial 3, [41, 30, 4, 31, 19], ⟨247, true, (16677/100000)⟩⟩, ⟨.polynomial 4, [38, 31, 3, 32, 20], ⟨347, true, (145741/1000000)⟩⟩, ⟨.polynomial 8, [16, 3, 5, 39, 26], ⟨139, true, (301569/1000000)⟩⟩, ⟨.polynomial 9, [6, 31, 9, 32, 21], ⟨259, true, (76647/500000)⟩⟩, ⟨.polynomial 12, [41, 42, 5, 19, 6, 44, 25], ⟨246, true, (175053/1000000)⟩⟩]
def state27 : List Endpoint := [⟨246, true, (175053/1000000)⟩, ⟨259, true, (76647/500000)⟩, ⟨139, true, (301569/1000000)⟩, ⟨347, true, (145741/1000000)⟩, ⟨247, true, (16677/100000)⟩, ⟨239, true, (27967/125000)⟩, ⟨149, true, (182081/500000)⟩, ⟨349, true, (394581/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 13, [6, 47, 2, 14, 7, 44, 13], ⟨289, true, (16769/62500)⟩⟩, ⟨.polynomial 14, [52, 0, 49, 10, 16, 44, 32], ⟨468, true, (11733/62500)⟩⟩, ⟨.polynomial 17, [41, 8, 35, 44, 24, 38, 27], ⟨379, true, (7793/50000)⟩⟩, ⟨.polynomial 34, [24, 19, 49, 42, 22, 40, 16], ⟨257, true, (64303/500000)⟩⟩, ⟨.polynomial 35, [50, 37, 10, 0, 12, 41, 32], ⟨157, true, (140889/1000000)⟩⟩, ⟨.polynomial 18, [56, 53, 3], ⟨48, true, (11679/31250)⟩⟩, ⟨.polynomial 19, [10, 17, 41], ⟨249, true, (478109/1000000)⟩⟩, ⟨.polynomial 21, [10, 4, 42], ⟨349, true, (394601/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (394601/1000000)⟩, ⟨249, true, (478109/1000000)⟩, ⟨48, true, (11679/31250)⟩, ⟨157, true, (140889/1000000)⟩, ⟨257, true, (64303/500000)⟩, ⟨379, true, (7793/50000)⟩, ⟨468, true, (11733/62500)⟩, ⟨289, true, (16769/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [45, 44, 3], ⟨145, true, (326889/1000000)⟩⟩, ⟨.polynomial 24, [3, 41], ⟨248, true, (121653/1000000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (673111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [43, 11, 62, 65, 60, 19, 17], ⟨169, true, (41053/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [42, 49, 8, 16, 20, 18, 46], ⟨179, true, (35641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [40, 50, 52, 16, 18, 6, 14], ⟨279, true, (218633/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [38, 1, 49, 50, 60, 7], ⟨247, true, (166793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [39, 2, 50, 51, 57, 7], ⟨347, true, (29149/200000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (29149/200000)⟩, ⟨247, true, (166793/1000000)⟩, ⟨279, true, (218633/1000000)⟩, ⟨179, true, (35641/200000)⟩, ⟨169, true, (41053/250000)⟩, ⟨134, false, (673111/1000000)⟩, ⟨248, true, (121653/1000000)⟩, ⟨145, true, (326889/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 29, [1, 2, 51], ⟨249, true, (239213/500000)⟩⟩, ⟨.polynomial 30, [62, 60, 5], ⟨129, true, (87553/250000)⟩⟩, ⟨.polynomial 31, [2, 15, 53], ⟨349, true, (78921/200000)⟩⟩, ⟨.polynomial 1, [55, 54, 6], ⟨149, true, (72841/200000)⟩⟩, ⟨.polynomial 33, [41, 22, 39, 1, 9], ⟨239, true, (223769/1000000)⟩⟩, ⟨.polynomial 3, [67, 56, 4, 57, 45], ⟨247, true, (166849/1000000)⟩⟩, ⟨.polynomial 8, [41, 2, 4, 64, 51], ⟨139, true, (75399/250000)⟩⟩, ⟨.polynomial 9, [5, 56, 9, 57, 46], ⟨259, true, (7669/50000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (7669/50000)⟩, ⟨139, true, (75399/250000)⟩, ⟨247, true, (166849/1000000)⟩, ⟨239, true, (223769/1000000)⟩, ⟨149, true, (72841/200000)⟩, ⟨349, true, (78921/200000)⟩, ⟨129, true, (87553/250000)⟩, ⟨249, true, (239213/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [66, 67, 4, 44, 5, 69, 50], ⟨246, true, (21883/125000)⟩⟩, ⟨.polynomial 13, [5, 72, 2, 15, 6, 69, 14], ⟨289, true, (268389/1000000)⟩⟩, ⟨.polynomial 14, [77, 0, 74, 9, 20, 69, 57], ⟨468, true, (93937/500000)⟩⟩, ⟨.polynomial 17, [66, 7, 60, 69, 49, 63, 52], ⟨379, true, (155867/1000000)⟩⟩, ⟨.polynomial 34, [49, 23, 74, 67, 47, 65, 17], ⟨257, true, (64309/500000)⟩⟩, ⟨.polynomial 35, [75, 62, 9, 0, 11, 66, 57], ⟨157, true, (140903/1000000)⟩⟩, ⟨.polynomial 18, [81, 78, 3], ⟨48, true, (186937/500000)⟩⟩, ⟨.polynomial 19, [9, 17, 66], ⟨249, true, (239241/500000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (239241/500000)⟩, ⟨48, true, (186937/500000)⟩, ⟨157, true, (140903/1000000)⟩, ⟨257, true, (64309/500000)⟩, ⟨379, true, (155867/1000000)⟩, ⟨468, true, (93937/500000)⟩, ⟨289, true, (268389/1000000)⟩, ⟨246, true, (21883/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨249, true, (239241/500000)⟩, ⟨48, true, (186937/500000)⟩, ⟨157, true, (140903/1000000)⟩, ⟨257, true, (64309/500000)⟩, ⟨379, true, (155867/1000000)⟩, ⟨246, true, (21883/125000)⟩, ⟨259, true, (7669/50000)⟩, ⟨247, true, (166849/1000000)⟩, ⟨239, true, (223769/1000000)⟩, ⟨149, true, (72841/200000)⟩, ⟨129, true, (87553/250000)⟩, ⟨347, true, (29149/200000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (100093/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (5214749611101/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 14, 16, 51, 53, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [11, 4, 24], ⟨349, true, (98653/250000)⟩⟩, ⟨.polynomial 22, [27, 26, 3], ⟨145, true, (326903/1000000)⟩⟩, ⟨.polynomial 24, [3, 23], ⟨248, true, (1217/10000)⟩⟩, ⟨.polynomial 26, [1], ⟨134, false, (673097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [25, 9, 44, 47, 42, 14, 13], ⟨169, true, (164221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [24, 31, 8, 12, 15, 14, 28], ⟨179, true, (178221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [22, 32, 34, 17, 14, 6, 12], ⟨279, true, (109379/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [21, 1, 31, 32, 42, 7], ⟨247, true, (83429/500000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (83429/500000)⟩, ⟨279, true, (109379/500000)⟩, ⟨179, true, (178221/1000000)⟩, ⟨169, true, (164221/1000000)⟩, ⟨134, false, (673097/1000000)⟩, ⟨248, true, (1217/10000)⟩, ⟨145, true, (326903/1000000)⟩, ⟨349, true, (98653/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [22, 2, 32, 33, 39, 7], ⟨347, true, (145747/1000000)⟩⟩, ⟨.polynomial 29, [1, 2, 33], ⟨249, true, (59827/125000)⟩⟩, ⟨.polynomial 30, [44, 42, 5], ⟨129, true, (350221/1000000)⟩⟩, ⟨.polynomial 37, [2, 39, 37], ⟨345, true, (331747/1000000)⟩⟩, ⟨.polynomial 31, [3, 16, 36], ⟨349, true, (197307/500000)⟩⟩, ⟨.polynomial 1, [38, 37, 7], ⟨149, true, (364221/1000000)⟩⟩, ⟨.polynomial 8, [26, 0, 3, 45, 32], ⟨139, true, (150803/500000)⟩⟩, ⟨.polynomial 11, [3, 54, 13, 56, 44, 55, 11], ⟨56, true, (1893/12500)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (1893/12500)⟩, ⟨139, true, (150803/500000)⟩, ⟨149, true, (364221/1000000)⟩, ⟨349, true, (197307/500000)⟩, ⟨345, true, (331747/1000000)⟩, ⟨129, true, (350221/1000000)⟩, ⟨249, true, (59827/125000)⟩, ⟨347, true, (145747/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [2, 52, 1, 13, 3, 49, 12], ⟨289, true, (268423/1000000)⟩⟩, ⟨.polynomial 14, [57, 0, 54, 7, 18, 49, 37], ⟨468, true, (5873/31250)⟩⟩, ⟨.polynomial 34, [31, 20, 53, 46, 30, 44, 14], ⟨257, true, (128623/1000000)⟩⟩, ⟨.polynomial 35, [54, 41, 5, 0, 8, 45, 36], ⟨157, true, (140909/1000000)⟩⟩, ⟨.polynomial 18, [60, 57, 2], ⟨48, true, (23371/62500)⟩⟩, ⟨.polynomial 22, [47, 46, 1], ⟨145, true, (326909/1000000)⟩⟩, ⟨.polynomial 26, [0], ⟨134, false, (673091/1000000)⟩⟩, ⟨.polynomial 38, [11], ⟨135, false, (668253/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (668253/1000000)⟩, ⟨134, false, (673091/1000000)⟩, ⟨145, true, (326909/1000000)⟩, ⟨48, true, (23371/62500)⟩, ⟨157, true, (140909/1000000)⟩, ⟨257, true, (128623/1000000)⟩, ⟨468, true, (5873/31250)⟩, ⟨289, true, (268423/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨135, false, (668253/1000000)⟩, ⟨134, false, (673091/1000000)⟩, ⟨48, true, (23371/62500)⟩, ⟨157, true, (140909/1000000)⟩, ⟨56, true, (1893/12500)⟩, ⟨149, true, (364221/1000000)⟩, ⟨345, true, (331747/1000000)⟩, ⟨129, true, (350221/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 3, 4, 8, 10, 12, 13, 39, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 60, 61, 63, 64, 66, 68, 69] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [8, 3, 12, 13, 22, 4, 21], ⟨67, true, (5133/50000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (5133/50000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-23371/62500),[])]
def factor1 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-350221/1000000),[])]
def factor2 : Polynomial := [((668253/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((673091/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((668253/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-364221/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6]), (-1,[1])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-5133/50000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (23371/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((23371/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (350221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((350221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (331747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((331747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (673091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((673091/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (668253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((668253/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (364221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((364221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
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
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨67, true, (5133/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((5133/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32277/250000),(494809/1000000)), ((138199/1000000),(200177/500000)), ((582063/1000000),(85469/100000)), ((501243/1000000),(376099/500000)), ((501243/1000000),(376099/500000)), ((136553/250000),(12532/15625)), ((161467/1000000),(200177/500000)), ((13843/62500),(511629/1000000)), ((74757/125000),(220/251)), ((599421/1000000),(768841/1000000)), ((761477/1000000),1), ((32277/250000),(395179/1000000)), ((282389/1000000),(548621/1000000)), ((441801/500000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((29479/62500),(800443/1000000)), ((23343/55000),(791309/1000000)), ((529671/1000000),(858347/1000000)), ((31/251),(110777/200000)), ((43301/200000),(64149/100000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(502559/1000000)), ((192111/1000000),(31657/55000)), ((107563/125000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(29479/62500)⟩, ⟨0,11,false,(502559/1000000)⟩, ⟨1,12,true,(192111/1000000)⟩, ⟨2,4,false,(823487/1000000)⟩, ⟨3,3,false,(800443/1000000)⟩, ⟨4,4,false,(791309/1000000)⟩, ⟨5,5,false,(858347/1000000)⟩, ⟨5,13,true,(107563/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((29479/62500),(800443/1000000)), ((23343/55000),(791309/1000000)), ((529671/1000000),(844793/1000000)), ((16117/125000),(464343/1000000)), ((43301/200000),(38401/62500)), ((265491/500000),(220/251)), ((142957/250000),(871131/1000000)), ((702049/1000000),1), ((31/251),(502559/1000000)), ((192111/1000000),(31657/55000)), ((107563/125000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(844793/1000000)⟩, ⟨7,6,true,(16117/125000)⟩, ⟨8,6,false,(541779/1000000)⟩, ⟨8,7,false,(38401/62500)⟩, ⟨9,9,false,(871131/1000000)⟩, ⟨10,9,true,(142957/250000)⟩, ⟨11,6,false,(464343/1000000)⟩, ⟨12,8,true,(265491/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(529893/1000000)), ((16117/125000),(464343/1000000)), ((529671/1000000),(862617/1000000)), ((29479/62500),(791309/1000000)), ((29479/62500),(791309/1000000)), ((529671/1000000),(844793/1000000)), ((16117/125000),(464343/1000000)), ((43301/200000),(288837/500000)), ((265491/500000),(220/251)), ((142957/250000),(836397/1000000)), ((702049/1000000),1), ((31/251),(502559/1000000)), ((192111/1000000),(31657/55000)), ((107563/125000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(836397/1000000)⟩, ⟨14,7,false,(288837/500000)⟩, ⟨15,2,false,(862617/1000000)⟩, ⟨16,1,true,(16117/125000)⟩, ⟨17,1,false,(464343/1000000)⟩, ⟨18,3,false,(791309/1000000)⟩, ⟨18,4,true,(29479/62500)⟩, ⟨19,0,false,(529893/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63379/500000),(521359/1000000)), ((1619/12500),(464343/1000000)), ((550341/1000000),(862617/1000000)), ((487291/1000000),(791309/1000000)), ((29479/62500),(791309/1000000)), ((538969/1000000),(844793/1000000)), ((16117/125000),(464343/1000000)), ((43301/200000),(288837/500000)), ((265491/500000),(220/251)), ((142957/250000),(836397/1000000)), ((702049/1000000),1), ((126859/1000000),(417373/1000000)), ((192111/1000000),(31657/55000)), ((107563/125000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(550341/1000000)⟩, ⟨20,5,true,(538969/1000000)⟩, ⟨21,0,true,(63379/500000)⟩, ⟨22,1,true,(1619/12500)⟩, ⟨23,0,false,(521359/1000000)⟩, ⟨0,3,true,(487291/1000000)⟩, ⟨0,11,false,(417373/1000000)⟩, ⟨24,11,true,(126859/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63379/500000),(521359/1000000)), ((1619/12500),(464343/1000000)), ((550341/1000000),(172007/200000)), ((487291/1000000),(782677/1000000)), ((29479/62500),(153823/200000)), ((538969/1000000),(819947/1000000)), ((16117/125000),(464343/1000000)), ((43301/200000),(288837/500000)), ((265491/500000),(220/251)), ((142957/250000),(836397/1000000)), ((147991/200000),1), ((126859/1000000),(417373/1000000)), ((252601/1000000),(31657/55000)), ((174689/200000),1)]
def cutGroup4 : List Cut := [⟨1,12,true,(252601/1000000)⟩, ⟨25,2,false,(172007/200000)⟩, ⟨25,10,true,(147991/200000)⟩, ⟨3,3,false,(782677/1000000)⟩, ⟨4,4,false,(153823/200000)⟩, ⟨5,5,false,(418577/500000)⟩, ⟨5,13,true,(174689/200000)⟩, ⟨6,5,false,(819947/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63379/500000),(521359/1000000)), ((1619/12500),(464343/1000000)), ((550341/1000000),(172007/200000)), ((487291/1000000),(782677/1000000)), ((29479/62500),(153823/200000)), ((538969/1000000),(819947/1000000)), ((27841/200000),(430873/1000000)), ((219771/1000000),(288837/500000)), ((115507/200000),(220/251)), ((586673/1000000),(781087/1000000)), ((147991/200000),1), ((126859/1000000),(417373/1000000)), ((252601/1000000),(283697/500000)), ((174689/200000),1)]
def cutGroup5 : List Cut := [⟨6,12,false,(283697/500000)⟩, ⟨7,6,true,(67081/500000)⟩, ⟨10,9,true,(586673/1000000)⟩, ⟨26,7,true,(219771/1000000)⟩, ⟨27,6,true,(27841/200000)⟩, ⟨11,6,false,(430873/1000000)⟩, ⟨12,8,true,(115507/200000)⟩, ⟨13,9,false,(781087/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127307/1000000),(521359/1000000)), ((33567/250000),(430873/1000000)), ((550341/1000000),(53631/62500)), ((487291/1000000),(153823/200000)), ((487291/1000000),(153823/200000)), ((538969/1000000),(819947/1000000)), ((27841/200000),(430873/1000000)), ((219771/1000000),(270477/500000)), ((115507/200000),(220/251)), ((586673/1000000),(781087/1000000)), ((147991/200000),1), ((127307/1000000),(417373/1000000)), ((252601/1000000),(283697/500000)), ((174689/200000),1)]
def cutGroup6 : List Cut := [⟨14,7,false,(270477/500000)⟩, ⟨28,0,true,(127307/1000000)⟩, ⟨29,11,true,(127307/1000000)⟩, ⟨15,2,false,(53631/62500)⟩, ⟨16,1,true,(33567/250000)⟩, ⟨17,1,false,(430873/1000000)⟩, ⟨18,3,false,(153823/200000)⟩, ⟨18,4,true,(487291/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128483/1000000),(494809/1000000)), ((134497/1000000),(430873/1000000)), ((568443/1000000),(53631/62500)), ((501243/1000000),(153823/200000)), ((487291/1000000),(153823/200000)), ((543171/1000000),(819947/1000000)), ((27841/200000),(430873/1000000)), ((219771/1000000),(270477/500000)), ((115507/200000),(220/251)), ((586673/1000000),(781087/1000000)), ((147991/200000),1), ((127307/1000000),(395179/1000000)), ((252601/1000000),(283697/500000)), ((174689/200000),1)]
def cutGroup7 : List Cut := [⟨19,0,false,(64541/125000)⟩, ⟨20,2,true,(568443/1000000)⟩, ⟨20,5,true,(543171/1000000)⟩, ⟨21,0,true,(128483/1000000)⟩, ⟨22,1,true,(134497/1000000)⟩, ⟨23,0,false,(494809/1000000)⟩, ⟨0,3,true,(501243/1000000)⟩, ⟨0,11,false,(395179/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128483/1000000),(494809/1000000)), ((134497/1000000),(430873/1000000)), ((568443/1000000),(427411/500000)), ((501243/1000000),(153823/200000)), ((487291/1000000),(376099/500000)), ((543171/1000000),(812233/1000000)), ((27841/200000),(430873/1000000)), ((219771/1000000),(270477/500000)), ((115507/200000),(220/251)), ((586673/1000000),(781087/1000000)), ((761477/1000000),1), ((32131/250000),(395179/1000000)), ((282389/1000000),(283697/500000)), ((441801/500000),1)]
def cutGroup8 : List Cut := [⟨24,11,true,(32131/250000)⟩, ⟨1,12,true,(282389/1000000)⟩, ⟨25,2,false,(427411/500000)⟩, ⟨25,10,true,(761477/1000000)⟩, ⟨2,4,false,(47973/62500)⟩, ⟨4,4,false,(376099/500000)⟩, ⟨5,5,false,(812233/1000000)⟩, ⟨5,13,true,(441801/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128483/1000000),(494809/1000000)), ((134497/1000000),(430873/1000000)), ((568443/1000000),(427411/500000)), ((501243/1000000),(153823/200000)), ((487291/1000000),(376099/500000)), ((543171/1000000),(12532/15625)), ((161467/1000000),(200177/500000)), ((13843/62500),(530633/1000000)), ((74757/125000),(220/251)), ((599421/1000000),(781087/1000000)), ((761477/1000000),1), ((32131/250000),(395179/1000000)), ((282389/1000000),(548621/1000000)), ((441801/500000),1)]
def cutGroup9 : List Cut := [⟨6,5,false,(12532/15625)⟩, ⟨6,12,false,(548621/1000000)⟩, ⟨30,7,false,(530633/1000000)⟩, ⟨10,9,true,(599421/1000000)⟩, ⟨26,7,true,(13843/62500)⟩, ⟨27,6,true,(161467/1000000)⟩, ⟨11,6,false,(200177/500000)⟩, ⟨12,8,true,(74757/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32277/250000),(494809/1000000)), ((138199/1000000),(200177/500000)), ((568443/1000000),(85469/100000)), ((501243/1000000),(376099/500000)), ((487291/1000000),(376099/500000)), ((543171/1000000),(12532/15625)), ((161467/1000000),(200177/500000)), ((13843/62500),(511629/1000000)), ((74757/125000),(220/251)), ((599421/1000000),(768841/1000000)), ((761477/1000000),1), ((32277/250000),(395179/1000000)), ((282389/1000000),(548621/1000000)), ((441801/500000),1)]
def cutGroup10 : List Cut := [⟨13,9,false,(768841/1000000)⟩, ⟨14,7,false,(511629/1000000)⟩, ⟨28,0,true,(32277/250000)⟩, ⟨29,11,true,(32277/250000)⟩, ⟨15,2,false,(85469/100000)⟩, ⟨16,1,true,(138199/1000000)⟩, ⟨17,1,false,(200177/500000)⟩, ⟨18,3,false,(376099/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨18,4,true,(501243/1000000)⟩, ⟨20,2,true,(582063/1000000)⟩, ⟨20,5,true,(136553/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact coordinate_bounds p hbox hs hstate35


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-350965609767/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((88033170843/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-31355645607551/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-10272534567/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((18202523201/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-334018794463/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-34450446919/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7104346990399/251000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-60696134057/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-7017957211/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-904565859/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((73169813951/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-8289740487/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-37476735527/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-188110524683/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-5087930833/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-44601957957/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (478458937749/1000000000000)⟩, ⟨458, false, (46234621947/125000000000)⟩, ⟨457, false, (44035919713/250000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨389, false, (268180935823/500000000000)⟩, ⟨139, false, (171877859843/250000000000)⟩, ⟨138, false, (565224609253/1000000000000)⟩, ⟨358, false, (22493768339/50000000000)⟩, ⟨349, false, (160837795863/250000000000)⟩, ⟨134, false, (15460643189/20000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨125, false, (5332420129/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨245, false, (169956934077/250000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨234, false, (269471548609/500000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨34, false, (71479680441/100000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354676133271/1000000000000)⟩, ⟨157, true, (51964773793/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (153243174029/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨349, true, (281811150387/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (183648394543/1000000000000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (260497000253/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (209161132013/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (264104240487/500000000000)⟩, ⟨245, true, (41873705861/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (181709/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27103626831/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (478458937749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((478458937749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (46234621947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((46234621947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (44035919713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((44035919713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (243806795931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((243806795931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (268180935823/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((268180935823/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (171877859843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((171877859843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (565224609253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((565224609253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (22493768339/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((22493768339/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (160837795863/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((160837795863/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (15460643189/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((15460643189/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11968241059/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11968241059/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (21079622937/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((21079622937/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (4056806647/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((4056806647/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (745819111069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((745819111069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5332420129/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5332420129/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (78952677183/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((78952677183/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (15903175597/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((15903175597/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (169956934077/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((169956934077/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (2244766303/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((2244766303/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (269471548609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((269471548609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (217723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((217723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (33647/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((33647/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (217723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((217723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (153161033897/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((153161033897/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (62309/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((62309/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (136872387239/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((136872387239/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (71479680441/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((71479680441/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (473717846003/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((473717846003/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (143612394449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((143612394449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (298927857853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((298927857853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (354676133271/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-354676133271/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (51964773793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-51964773793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,7) false (153243174029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-153243174029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1616379627/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1616379627/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (281811150387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-281811150387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (183648394543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-183648394543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (50777744539/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-50777744539/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (260497000253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-260497000253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (209161132013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-209161132013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (264104240487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-264104240487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (41873705861/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-41873705861/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (181709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-181709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (27103626831/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-27103626831/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(-1,[235, 457]), (-1,[245, 357]), (1,[257, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (-1,[257, 479]), (1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [[(-1,[135, 479]), (1,[157, 349]), (-1,[137, 459]), (-1,[357, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(-1,[135]), (1,[137]), (-1,[357]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [[(-1,[134, 579]), (-1,[149, 357]), (-1,[139, 457]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (1,9,5,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 0 5 1 6
def clause : Clause := [[(-1,[15, 269]), (1,[156, 29]), (-1,[16, 259]), (-1,[56, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (6,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,8,9)
def clause : Clause := [[(-1,[48]), (1,[89]), (-1,[49]), (1,[489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [[(-1,[14, 489]), (-1,[48, 149]), (1,[49, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,3,5,1,7⟩
def clause : Clause := [[(1,[359, 179]), (-1,[139, 579]), (-1,[379, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 7 2 3 1 9
def clause : Clause := [[(-1,[123, 479]), (1,[139, 247]), (-1,[129, 347]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 5 1 2 3 4 9
def clause : Clause := [[(-1,[234, 159]), (-1,[349, 125]), (1,[249, 135]), (-1,[239, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(-1,[14, 68]), (-1,[46, 18]), (1,[48, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 3 0 4 1 8
def clause : Clause := [[(-1,[14, 238]), (1,[148, 23]), (1,[18, 234]), (-1,[48, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 3 0 1 6 8
def clause : Clause := [[(-1,[16, 238]), (-1,[168, 23]), (-1,[68, 123]), (1,[18, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 3 4 1 7 9
def clause : Clause := [[(-1,[147, 239]), (-1,[179, 234]), (-1,[479, 123]), (1,[149, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 9 3 4 5 7
def clause : Clause := [[(1,[345, 279]), (-1,[457, 239]), (-1,[357, 249]), (-1,[347, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (-1,[479, 235]), (1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [[(-1,[167, 359]), (1,[679, 135]), (-1,[179, 356]), (-1,[169, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 5 1 2 3 7 9
def clause : Clause := [[(-1,[237, 159]), (-1,[379, 125]), (1,[279, 135]), (-1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(1,[347, 159]), (-1,[479, 135]), (-1,[379, 145]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 68, 47], ⟨34, true, (23103/62500)⟩⟩, ⟨.polynomial 1, [25, 69, 64], ⟨468, false, (43709/100000)⟩⟩, ⟨.polynomial 2, [42, 39, 36], ⟨145, true, (289929/1000000)⟩⟩, ⟨.polynomial 2, [6, 43, 40], ⟨157, false, (150807/500000)⟩⟩, ⟨.polynomial 3, [4, 41, 39], ⟨179, false, (292459/1000000)⟩⟩, ⟨.polynomial 4, [66, 62, 65, 63, 18], ⟨234, true, (50327/500000)⟩⟩, ⟨.polynomial 5, [0, 59, 67, 62, 22], ⟨239, true, (91047/500000)⟩⟩, ⟨.polynomial 6, [65, 58, 63, 62, 19], ⟨246, true, (2119/12500)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (2119/12500)⟩, ⟨239, true, (91047/500000)⟩, ⟨234, true, (50327/500000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨157, false, (150807/500000)⟩, ⟨145, true, (289929/1000000)⟩, ⟨468, false, (43709/100000)⟩, ⟨34, true, (23103/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 58, 62, 59, 20], ⟨268, true, (48311/500000)⟩⟩, ⟨.polynomial 8, [70, 55, 69, 57, 15], ⟨234, true, (129453/1000000)⟩⟩, ⟨.polynomial 8, [71, 56, 70, 58, 29], ⟨138, true, (67883/500000)⟩⟩, ⟨.polynomial 9, [60, 0, 57, 55, 20], ⟨358, true, (111227/1000000)⟩⟩, ⟨.polynomial 10, [70, 47, 68, 49, 12], ⟨247, true, (183981/1000000)⟩⟩, ⟨.polynomial 11, [61, 48, 58, 50, 13], ⟨347, true, (6139/40000)⟩⟩, ⟨.polynomial 12, [76, 54, 73, 57, 24], ⟨257, true, (12547/125000)⟩⟩, ⟨.polynomial 13, [59, 55, 58, 12, 25], ⟨157, true, (39201/250000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (39201/250000)⟩, ⟨257, true, (12547/125000)⟩, ⟨347, true, (6139/40000)⟩, ⟨247, true, (183981/1000000)⟩, ⟨358, true, (111227/1000000)⟩, ⟨138, true, (67883/500000)⟩, ⟨234, true, (129453/1000000)⟩, ⟨268, true, (48311/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [60, 47, 59, 48, 12], ⟨359, true, (94081/500000)⟩⟩, ⟨.polynomial 15, [87, 53, 81, 65, 22], ⟨14, true, (45477/250000)⟩⟩, ⟨.polynomial 16, [88, 50, 82, 62, 23], ⟨15, true, (107707/1000000)⟩⟩, ⟨.polynomial 17, [80, 55, 72, 67, 35], ⟨139, true, (276059/1000000)⟩⟩, ⟨.polynomial 18, [7, 51, 5, 55, 22], ⟨279, true, (75067/500000)⟩⟩, ⟨.polynomial 19, [74, 52, 0, 53, 16], ⟨259, true, (136461/1000000)⟩⟩, ⟨.polynomial 20, [77, 88, 73, 4, 75, 90, 51], ⟨169, true, (115097/1000000)⟩⟩, ⟨.polynomial 21, [59, 95, 76, 91, 79, 88, 39], ⟨69, true, (28547/250000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (28547/250000)⟩, ⟨169, true, (115097/1000000)⟩, ⟨259, true, (136461/1000000)⟩, ⟨279, true, (75067/500000)⟩, ⟨139, true, (276059/1000000)⟩, ⟨15, true, (107707/1000000)⟩, ⟨14, true, (45477/250000)⟩, ⟨359, true, (94081/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [8, 75, 55, 79, 56, 76, 19], ⟨256, true, (109009/1000000)⟩⟩, ⟨.polynomial 23, [24, 76, 93, 18, 94, 81, 52], ⟨346, true, (95221/500000)⟩⟩, ⟨.polynomial 24, [94, 76, 89, 82, 93, 77, 53], ⟨468, true, (94019/500000)⟩⟩, ⟨.polynomial 25, [64, 10, 62, 71, 63, 70, 37], ⟨179, true, (95617/500000)⟩⟩, ⟨.polynomial 26, [71, 64, 59, 76, 11, 65, 31], ⟨379, true, (37189/200000)⟩⟩, ⟨.polynomial 27, [73, 64, 70, 67, 72, 65, 37], ⟨157, true, (31881/200000)⟩⟩, ⟨.polynomial 28, [20, 0, 88, 73, 91, 70, 39], ⟨257, true, (24761/200000)⟩⟩, ⟨.polynomial 29, [21, 3, 89, 2, 92, 66, 40], ⟨279, true, (48161/250000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (48161/250000)⟩, ⟨257, true, (24761/200000)⟩, ⟨157, true, (31881/200000)⟩, ⟨379, true, (37189/200000)⟩, ⟨179, true, (95617/500000)⟩, ⟨468, true, (94019/500000)⟩, ⟨346, true, (95221/500000)⟩, ⟨256, true, (109009/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [101, 100, 6], ⟨34, true, (188221/500000)⟩⟩, ⟨.polynomial 31, [101, 96, 6], ⟨48, true, (187019/500000)⟩⟩, ⟨.polynomial 32, [21, 3, 74], ⟨245, true, (200393/500000)⟩⟩, ⟨.polynomial 33, [22, 3, 70], ⟨249, true, (3757/8000)⟩⟩, ⟨.polynomial 34, [91, 27, 66], ⟨128, true, (141311/500000)⟩⟩, ⟨.polynomial 35, [92, 88, 14], ⟨129, true, (301097/1000000)⟩⟩, ⟨.polynomial 36, [24, 81, 78], ⟨345, true, (13579/40000)⟩⟩, ⟨.polynomial 37, [25, 10, 74], ⟨349, true, (21621/50000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (21621/50000)⟩, ⟨345, true, (13579/40000)⟩, ⟨129, true, (301097/1000000)⟩, ⟨128, true, (141311/500000)⟩, ⟨249, true, (3757/8000)⟩, ⟨245, true, (200393/500000)⟩, ⟨48, true, (187019/500000)⟩, ⟨34, true, (188221/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [84, 83, 36], ⟨137, true, (308627/1000000)⟩⟩, ⟨.polynomial 39, [81, 78, 11], ⟨145, true, (69081/200000)⟩⟩, ⟨.polynomial 40, [79, 77, 14], ⟨149, true, (188617/500000)⟩⟩, ⟨.polynomial 41, [9, 72], ⟨248, true, (38861/250000)⟩⟩, ⟨.polynomial 42, [2], ⟨134, false, (130919/200000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (26421/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [75, 38, 114, 118, 110, 8, 3], ⟨169, true, (33917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [74, 98, 23, 119, 14, 37, 7], ⟨346, true, (11871/50000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (11871/50000)⟩, ⟨169, true, (33917/200000)⟩, ⟨135, false, (26421/40000)⟩, ⟨134, false, (130919/200000)⟩, ⟨248, true, (38861/250000)⟩, ⟨149, true, (188617/500000)⟩, ⟨145, true, (69081/200000)⟩, ⟨137, true, (308627/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨346, true, (11871/50000)⟩, ⟨169, true, (33917/200000)⟩, ⟨135, false, (26421/40000)⟩, ⟨134, false, (130919/200000)⟩, ⟨248, true, (38861/250000)⟩, ⟨149, true, (188617/500000)⟩, ⟨145, true, (69081/200000)⟩, ⟨137, true, (308627/1000000)⟩, ⟨349, true, (21621/50000)⟩, ⟨345, true, (13579/40000)⟩, ⟨128, true, (141311/500000)⟩, ⟨249, true, (3757/8000)⟩, ⟨245, true, (200393/500000)⟩, ⟨48, true, (187019/500000)⟩, ⟨379, true, (37189/200000)⟩, ⟨179, true, (95617/500000)⟩, ⟨468, true, (94019/500000)⟩, ⟨256, true, (109009/1000000)⟩, ⟨69, true, (28547/250000)⟩, ⟨259, true, (136461/1000000)⟩, ⟨139, true, (276059/1000000)⟩, ⟨15, true, (107707/1000000)⟩, ⟨359, true, (94081/500000)⟩, ⟨347, true, (6139/40000)⟩, ⟨247, true, (183981/1000000)⟩, ⟨358, true, (111227/1000000)⟩, ⟨138, true, (67883/500000)⟩, ⟨234, true, (129453/1000000)⟩, ⟨239, true, (91047/500000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨468, false, (43709/100000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨458, false, (46234621947/125000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨389, false, (268180935823/500000000000)⟩, ⟨138, false, (565224609253/1000000000000)⟩, ⟨358, false, (22493768339/50000000000)⟩, ⟨349, false, (160837795863/250000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨125, false, (5332420129/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨245, false, (169956934077/250000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨234, false, (269471548609/500000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨34, false, (71479680441/100000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354676133271/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨289, true, (260497000253/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (264104240487/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (181709/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27103626831/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 20, 21, 23, 24, 26, 28, 29, 31, 34, 35, 36, 37, 38, 41, 43, 46, 48, 49, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 90, 91, 92, 94, 96, 98, 99, 103, 106, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 73, 18, 86, 85, 78, 22], ⟨356, true, (126861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 1, 83, 84, 22, 70, 7], ⟨156, true, (47979/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [54, 18, 81, 84, 55, 34], ⟨456, false, (267639/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 61, 82, 84, 90, 80, 79], ⟨236, true, (23741/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 71, 78, 0, 16, 13, 10], ⟨456, true, (175311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [51, 72, 79, 1, 29, 28, 68], ⟨467, true, (11751/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [48, 4, 80, 23, 82, 31, 32], ⟨368, true, (102313/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [47, 8, 80, 81, 17, 79], ⟨268, true, (97271/1000000)⟩⟩]
def state6 : List Endpoint := [⟨268, true, (97271/1000000)⟩, ⟨368, true, (102313/1000000)⟩, ⟨467, true, (11751/100000)⟩, ⟨456, true, (175311/500000)⟩, ⟨236, true, (23741/200000)⟩, ⟨456, false, (267639/500000)⟩, ⟨156, true, (47979/250000)⟩, ⟨356, true, (126861/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [46, 74, 76, 31, 36, 19, 27], ⟨279, true, (210047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [47, 75, 77, 32, 78, 15], ⟨157, true, (167581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,6, false⟩, [48, 76, 78, 33, 9, 5], ⟨567, true, (58701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [8, 0, 5, 77, 14, 13, 78], ⟨137, false, (264153/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [43, 27, 74, 75, 87, 23], ⟨247, true, (6061/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [44, 28, 75, 76, 84, 21], ⟨347, true, (182749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [45, 29, 76, 77, 47, 74], ⟨157, false, (139989/500000)⟩⟩, ⟨.polynomial 44, [11, 89, 82], ⟨123, true, (60941/200000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (60941/200000)⟩, ⟨157, false, (139989/500000)⟩, ⟨347, true, (182749/1000000)⟩, ⟨247, true, (6061/31250)⟩, ⟨137, false, (264153/500000)⟩, ⟨567, true, (58701/500000)⟩, ⟨157, true, (167581/1000000)⟩, ⟨279, true, (210047/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [3, 7, 78], ⟨249, true, (496999/1000000)⟩⟩, ⟨.polynomial 46, [34, 91, 15], ⟨125, true, (15757/40000)⟩⟩, ⟨.polynomial 47, [92, 10, 76], ⟨128, true, (283271/1000000)⟩⟩, ⟨.polynomial 48, [93, 92, 20], ⟨129, true, (71117/200000)⟩⟩, ⟨.polynomial 49, [6, 88, 86], ⟨345, true, (368749/1000000)⟩⟩, ⟨.polynomial 50, [7, 35, 83], ⟨349, true, (230847/500000)⟩⟩, ⟨.polynomial 2, [88, 85, 12], ⟨145, true, (353581/1000000)⟩⟩, ⟨.polynomial 51, [50, 92, 7, 2, 26], ⟨235, true, (273937/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (273937/1000000)⟩, ⟨145, true, (353581/1000000)⟩, ⟨349, true, (230847/500000)⟩, ⟨345, true, (368749/1000000)⟩, ⟨129, true, (71117/200000)⟩, ⟨128, true, (283271/1000000)⟩, ⟨125, true, (15757/40000)⟩, ⟨249, true, (496999/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (273937/1000000)⟩, ⟨145, true, (353581/1000000)⟩, ⟨349, true, (230847/500000)⟩, ⟨345, true, (368749/1000000)⟩, ⟨129, true, (71117/200000)⟩, ⟨128, true, (283271/1000000)⟩, ⟨125, true, (15757/40000)⟩, ⟨249, true, (496999/1000000)⟩, ⟨123, true, (60941/200000)⟩, ⟨157, false, (139989/500000)⟩, ⟨137, false, (264153/500000)⟩, ⟨279, true, (210047/1000000)⟩, ⟨368, true, (102313/1000000)⟩, ⟨236, true, (23741/200000)⟩, ⟨156, true, (47979/250000)⟩, ⟨135, false, (26421/40000)⟩, ⟨134, false, (130919/200000)⟩, ⟨248, true, (38861/250000)⟩, ⟨149, true, (188617/500000)⟩, ⟨137, true, (308627/1000000)⟩, ⟨48, true, (187019/500000)⟩, ⟨256, true, (109009/1000000)⟩, ⟨139, true, (276059/1000000)⟩, ⟨15, true, (107707/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨468, false, (43709/100000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨389, false, (268180935823/500000000000)⟩, ⟨138, false, (565224609253/1000000000000)⟩, ⟨358, false, (22493768339/50000000000)⟩, ⟨349, false, (160837795863/250000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨125, false, (5332420129/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨245, false, (169956934077/250000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨234, false, (269471548609/500000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨34, false, (71479680441/100000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354676133271/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (264104240487/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27103626831/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 20, 22, 26, 27, 28, 29, 31, 37, 41, 44, 45, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [8, 63, 68, 64, 29], ⟨234, true, (66841/500000)⟩⟩, ⟨.polynomial 8, [9, 64, 69, 65, 42], ⟨138, true, (140201/1000000)⟩⟩, ⟨.polynomial 52, [1, 24, 10, 4, 18], ⟨239, true, (271289/1000000)⟩⟩, ⟨.polynomial 9, [6, 1, 66, 65, 19], ⟨358, true, (9529/62500)⟩⟩, ⟨.polynomial 10, [71, 59, 11, 60, 30], ⟨247, true, (199273/1000000)⟩⟩, ⟨.polynomial 11, [69, 60, 7, 61, 31], ⟨347, true, (4711/25000)⟩⟩, ⟨.polynomial 14, [68, 58, 67, 59, 15], ⟨359, true, (202703/1000000)⟩⟩, ⟨.polynomial 53, [81, 8, 30, 71, 22], ⟨14, true, (232149/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (232149/1000000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨347, true, (4711/25000)⟩, ⟨247, true, (199273/1000000)⟩, ⟨358, true, (9529/62500)⟩, ⟨239, true, (271289/1000000)⟩, ⟨138, true, (140201/1000000)⟩, ⟨234, true, (66841/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [0, 61, 78, 9, 34], ⟨15, true, (2277/20000)⟩⟩, ⟨.polynomial 17, [17, 27, 13, 73, 47], ⟨139, true, (371627/1000000)⟩⟩, ⟨.polynomial 19, [14, 62, 21, 63, 34], ⟨259, true, (179867/1000000)⟩⟩, ⟨.polynomial 55, [71, 31, 23, 3, 9, 83, 59], ⟨168, true, (50067/500000)⟩⟩, ⟨.polynomial 56, [15, 83, 13, 85, 74, 84, 28], ⟨56, true, (176109/1000000)⟩⟩, ⟨.polynomial 57, [31, 86, 3, 85, 15, 84, 29], ⟨69, true, (85993/500000)⟩⟩, ⟨.polynomial 58, [17, 80, 15, 27, 78, 35, 29], ⟨246, true, (99631/500000)⟩⟩, ⟨.polynomial 59, [69, 28, 13, 36, 11, 81, 30], ⟨268, true, (13543/125000)⟩⟩]
def state10 : List Endpoint := [⟨268, true, (13543/125000)⟩, ⟨246, true, (99631/500000)⟩, ⟨69, true, (85993/500000)⟩, ⟨56, true, (176109/1000000)⟩, ⟨168, true, (50067/500000)⟩, ⟨259, true, (179867/1000000)⟩, ⟨139, true, (371627/1000000)⟩, ⟨15, true, (2277/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [17, 81, 69, 1, 73, 82, 42], ⟨256, true, (25107/200000)⟩⟩, ⟨.polynomial 61, [35, 85, 7, 34, 19, 22, 33], ⟨289, true, (341637/1000000)⟩⟩, ⟨.polynomial 24, [90, 0, 87, 25, 38, 83, 67], ⟨468, true, (238071/1000000)⟩⟩, ⟨.polynomial 25, [75, 12, 74, 81, 37, 80, 51], ⟨179, true, (106571/500000)⟩⟩, ⟨.polynomial 26, [81, 38, 72, 84, 13, 76, 47], ⟨379, true, (103727/500000)⟩⟩, ⟨.polynomial 27, [83, 76, 40, 78, 82, 39, 52], ⟨157, true, (34783/200000)⟩⟩, ⟨.polynomial 28, [21, 0, 89, 83, 30, 81, 38], ⟨257, true, (153851/1000000)⟩⟩, ⟨.polynomial 62, [87, 75, 41, 84, 13, 82, 54], ⟨157, true, (90827/500000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (90827/500000)⟩, ⟨257, true, (153851/1000000)⟩, ⟨157, true, (34783/200000)⟩, ⟨379, true, (103727/500000)⟩, ⟨179, true, (106571/500000)⟩, ⟨468, true, (238071/1000000)⟩, ⟨289, true, (341637/1000000)⟩, ⟨256, true, (25107/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [24, 4, 30, 3, 32, 76, 39], ⟨279, true, (127509/500000)⟩⟩, ⟨.polynomial 31, [97, 94, 6], ⟨48, true, (424071/1000000)⟩⟩, ⟨.polynomial 33, [21, 1, 81], ⟨249, true, (547291/1000000)⟩⟩, ⟨.polynomial 64, [10, 93, 41], ⟨125, true, (410451/1000000)⟩⟩, ⟨.polynomial 34, [94, 12, 16], ⟨128, true, (150739/500000)⟩⟩, ⟨.polynomial 36, [23, 90, 88], ⟨345, true, (9361/25000)⟩⟩, ⟨.polynomial 37, [24, 9, 85], ⟨349, true, (244447/500000)⟩⟩, ⟨.polynomial 39, [90, 87, 7], ⟨145, true, (183827/500000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (183827/500000)⟩, ⟨349, true, (244447/500000)⟩, ⟨345, true, (9361/25000)⟩, ⟨128, true, (150739/500000)⟩, ⟨125, true, (410451/1000000)⟩, ⟨249, true, (547291/1000000)⟩, ⟨48, true, (424071/1000000)⟩, ⟨279, true, (127509/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [88, 87, 12], ⟨149, true, (199571/500000)⟩⟩, ⟨.polynomial 41, [7, 84], ⟨248, true, (176237/1000000)⟩⟩, ⟨.polynomial 65, [58, 44], ⟨139, false, (60479/100000)⟩⟩, ⟨.polynomial 42, [3], ⟨134, false, (316173/500000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (15639/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [88, 22, 109, 113, 28, 9, 5], ⟨156, true, (49867/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [89, 23, 110, 114, 108, 42, 5], ⟨169, true, (45367/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 104, 25, 115, 114, 39, 32], ⟨356, true, (295189/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (295189/1000000)⟩, ⟨169, true, (45367/250000)⟩, ⟨156, true, (49867/250000)⟩, ⟨135, false, (15639/25000)⟩, ⟨134, false, (316173/500000)⟩, ⟨139, false, (60479/100000)⟩, ⟨248, true, (176237/1000000)⟩, ⟨149, true, (199571/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨356, true, (295189/1000000)⟩, ⟨169, true, (45367/250000)⟩, ⟨156, true, (49867/250000)⟩, ⟨135, false, (15639/25000)⟩, ⟨134, false, (316173/500000)⟩, ⟨139, false, (60479/100000)⟩, ⟨248, true, (176237/1000000)⟩, ⟨149, true, (199571/500000)⟩, ⟨145, true, (183827/500000)⟩, ⟨349, true, (244447/500000)⟩, ⟨128, true, (150739/500000)⟩, ⟨249, true, (547291/1000000)⟩, ⟨48, true, (424071/1000000)⟩, ⟨157, true, (90827/500000)⟩, ⟨257, true, (153851/1000000)⟩, ⟨379, true, (103727/500000)⟩, ⟨179, true, (106571/500000)⟩, ⟨289, true, (341637/1000000)⟩, ⟨256, true, (25107/200000)⟩, ⟨56, true, (176109/1000000)⟩, ⟨168, true, (50067/500000)⟩, ⟨259, true, (179867/1000000)⟩, ⟨139, true, (371627/1000000)⟩, ⟨15, true, (2277/20000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨347, true, (4711/25000)⟩, ⟨247, true, (199273/1000000)⟩, ⟨358, true, (9529/62500)⟩, ⟨239, true, (271289/1000000)⟩, ⟨138, true, (140201/1000000)⟩, ⟨234, true, (66841/500000)⟩, ⟨123, true, (60941/200000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨468, false, (43709/100000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨389, false, (268180935823/500000000000)⟩, ⟨358, false, (22493768339/50000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨125, false, (5332420129/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨245, false, (169956934077/250000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨234, false, (269471548609/500000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨34, false, (71479680441/100000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (264104240487/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 22, 23, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 48, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [49, 20, 74, 76, 81, 31, 73], ⟨236, true, (122257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [47, 66, 72, 0, 12, 10, 8], ⟨469, true, (218821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [47, 66, 16, 28, 33, 6, 5], ⟨137, false, (502169/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [45, 5, 74, 21, 76, 30, 32], ⟨368, true, (109783/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [44, 5, 74, 75, 14, 21], ⟨268, true, (5759/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 6, 75, 76, 35, 74, 14], ⟨346, true, (132149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 70, 72, 31, 34, 17, 27], ⟨279, true, (67251/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [41, 23, 67, 68, 79, 18], ⟨247, true, (209049/1000000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (209049/1000000)⟩, ⟨279, true, (67251/250000)⟩, ⟨346, true, (132149/500000)⟩, ⟨268, true, (5759/50000)⟩, ⟨368, true, (109783/1000000)⟩, ⟨137, false, (502169/1000000)⟩, ⟨469, true, (218821/500000)⟩, ⟨236, true, (122257/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [42, 24, 68, 69, 77, 17], ⟨347, true, (193727/1000000)⟩⟩, ⟨.polynomial 0, [87, 86, 3], ⟨34, true, (225149/500000)⟩⟩, ⟨.polynomial 66, [88, 29, 10], ⟨35, true, (282149/500000)⟩⟩, ⟨.polynomial 44, [10, 82, 76], ⟨123, true, (308257/1000000)⟩⟩, ⟨.polynomial 45, [4, 5, 72], ⟨249, true, (571053/1000000)⟩⟩, ⟨.polynomial 46, [31, 84, 15], ⟨125, true, (418003/1000000)⟩⟩, ⟨.polynomial 47, [85, 9, 34], ⟨128, true, (154157/500000)⟩⟩, ⟨.polynomial 48, [86, 85, 16], ⟨129, true, (91867/250000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (91867/250000)⟩, ⟨128, true, (154157/500000)⟩, ⟨125, true, (418003/1000000)⟩, ⟨249, true, (571053/1000000)⟩, ⟨123, true, (308257/1000000)⟩, ⟨35, true, (282149/500000)⟩, ⟨34, true, (225149/500000)⟩, ⟨347, true, (193727/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [7, 82, 80], ⟨345, true, (379727/1000000)⟩⟩, ⟨.polynomial 50, [8, 32, 77], ⟨349, true, (494181/1000000)⟩⟩, ⟨.polynomial 4, [6, 24, 91, 90, 59], ⟨234, true, (69353/500000)⟩⟩, ⟨.polynomial 51, [0, 86, 7, 2, 23], ⟨235, true, (298567/1000000)⟩⟩, ⟨.polynomial 67, [0, 88, 93, 3, 57], ⟨234, true, (140219/1000000)⟩⟩, ⟨.polynomial 8, [9, 89, 94, 90, 68], ⟨138, true, (70407/500000)⟩⟩, ⟨.polynomial 52, [1, 44, 10, 4, 26], ⟨239, true, (32331/100000)⟩⟩, ⟨.polynomial 68, [96, 5, 0, 91, 59], ⟨234, true, (28349/200000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (28349/200000)⟩, ⟨239, true, (32331/100000)⟩, ⟨138, true, (70407/500000)⟩, ⟨234, true, (140219/1000000)⟩, ⟨235, true, (298567/1000000)⟩, ⟨234, true, (69353/500000)⟩, ⟨349, true, (494181/1000000)⟩, ⟨345, true, (379727/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [7, 2, 92, 91, 28], ⟨358, true, (16063/100000)⟩⟩, ⟨.polynomial 69, [93, 47, 7, 3, 29], ⟨389, true, (82351/500000)⟩⟩, ⟨.polynomial 11, [95, 86, 8, 87, 60], ⟨347, true, (97377/500000)⟩⟩, ⟨.polynomial 70, [16, 86, 50, 51, 30], ⟨59, true, (120783/1000000)⟩⟩, ⟨.polynomial 15, [107, 35, 103, 97, 33], ⟨14, true, (262213/1000000)⟩⟩, ⟨.polynomial 16, [108, 88, 104, 96, 34], ⟨15, true, (122439/1000000)⟩⟩, ⟨.polynomial 71, [7, 37, 14, 12, 73], ⟨139, true, (393453/1000000)⟩⟩, ⟨.polynomial 19, [15, 89, 24, 90, 63], ⟨259, true, (202393/1000000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (202393/1000000)⟩, ⟨139, true, (393453/1000000)⟩, ⟨15, true, (122439/1000000)⟩, ⟨14, true, (262213/1000000)⟩, ⟨59, true, (120783/1000000)⟩, ⟨347, true, (97377/500000)⟩, ⟨389, true, (82351/500000)⟩, ⟨358, true, (16063/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨259, true, (202393/1000000)⟩, ⟨139, true, (393453/1000000)⟩, ⟨15, true, (122439/1000000)⟩, ⟨14, true, (262213/1000000)⟩, ⟨59, true, (120783/1000000)⟩, ⟨347, true, (97377/500000)⟩, ⟨389, true, (82351/500000)⟩, ⟨358, true, (16063/100000)⟩, ⟨234, true, (28349/200000)⟩, ⟨239, true, (32331/100000)⟩, ⟨138, true, (70407/500000)⟩, ⟨235, true, (298567/1000000)⟩, ⟨349, true, (494181/1000000)⟩, ⟨345, true, (379727/1000000)⟩, ⟨129, true, (91867/250000)⟩, ⟨128, true, (154157/500000)⟩, ⟨125, true, (418003/1000000)⟩, ⟨249, true, (571053/1000000)⟩, ⟨123, true, (308257/1000000)⟩, ⟨35, true, (282149/500000)⟩, ⟨34, true, (225149/500000)⟩, ⟨368, true, (109783/1000000)⟩, ⟨137, false, (502169/1000000)⟩, ⟨469, true, (218821/500000)⟩, ⟨236, true, (122257/1000000)⟩, ⟨356, true, (295189/1000000)⟩, ⟨169, true, (45367/250000)⟩, ⟨135, false, (15639/25000)⟩, ⟨134, false, (316173/500000)⟩, ⟨139, false, (60479/100000)⟩, ⟨248, true, (176237/1000000)⟩, ⟨149, true, (199571/500000)⟩, ⟨145, true, (183827/500000)⟩, ⟨48, true, (424071/1000000)⟩, ⟨157, true, (90827/500000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨468, false, (43709/100000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨34, false, (71479680441/100000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (264104240487/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 44, 45, 56, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [64, 33, 21, 3, 10, 76, 53], ⟨168, true, (113767/1000000)⟩⟩, ⟨.polynomial 56, [14, 76, 33, 78, 67, 77, 29], ⟨56, true, (185989/1000000)⟩⟩, ⟨.polynomial 57, [33, 79, 3, 78, 14, 77, 30], ⟨69, true, (189247/1000000)⟩⟩, ⟨.polynomial 72, [71, 72, 34, 27, 15, 73, 32], ⟨246, true, (234759/1000000)⟩⟩, ⟨.polynomial 60, [36, 73, 62, 0, 65, 74, 42], ⟨256, true, (13517/100000)⟩⟩, ⟨.polynomial 61, [36, 77, 6, 35, 17, 20, 33], ⟨289, true, (409307/1000000)⟩⟩, ⟨.polynomial 73, [9, 75, 81, 23, 82, 20, 60], ⟨146, true, (235727/1000000)⟩⟩, ⟨.polynomial 24, [83, 1, 80, 24, 40, 76, 61], ⟨468, true, (275717/1000000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (275717/1000000)⟩, ⟨146, true, (235727/1000000)⟩, ⟨289, true, (409307/1000000)⟩, ⟨256, true, (13517/100000)⟩, ⟨246, true, (234759/1000000)⟩, ⟨69, true, (189247/1000000)⟩, ⟨56, true, (185989/1000000)⟩, ⟨168, true, (113767/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 74, [10, 77, 83, 8, 6, 22, 62], ⟨156, true, (52011/250000)⟩⟩, ⟨.polynomial 75, [53, 36, 80, 44, 23, 22, 40], ⟨235, false, (619553/1000000)⟩⟩, ⟨.polynomial 25, [70, 45, 69, 76, 41, 75, 50], ⟨179, true, (108699/500000)⟩⟩, ⟨.polynomial 26, [76, 42, 68, 79, 46, 71, 50], ⟨379, true, (13227/62500)⟩⟩, ⟨.polynomial 76, [31, 72, 14, 17, 90, 75, 39], ⟨47, true, (163489/1000000)⟩⟩, ⟨.polynomial 77, [24, 73, 29, 18, 31, 76, 40], ⟨247, true, (4407/20000)⟩⟩, ⟨.polynomial 28, [22, 48, 85, 79, 32, 77, 42], ⟨257, true, (163739/1000000)⟩⟩, ⟨.polynomial 78, [86, 72, 46, 0, 29, 78, 59], ⟨157, true, (188281/1000000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (188281/1000000)⟩, ⟨257, true, (163739/1000000)⟩, ⟨247, true, (4407/20000)⟩, ⟨47, true, (163489/1000000)⟩, ⟨379, true, (13227/62500)⟩, ⟨179, true, (108699/500000)⟩, ⟨235, false, (619553/1000000)⟩, ⟨156, true, (52011/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [29, 15, 48, 37, 82, 8, 44], ⟨568, true, (14307/40000)⟩⟩, ⟨.polynomial 80, [25, 43, 85, 86, 35, 40, 62], ⟨369, true, (65349/250000)⟩⟩, ⟨.polynomial 81, [38, 7, 21, 6, 96, 77, 46], ⟨79, true, (709/2500)⟩⟩, ⟨.polynomial 63, [30, 8, 35, 7, 37, 76, 46], ⟨279, true, (291/1000)⟩⟩, ⟨.polynomial 82, [97, 18, 45], ⟨35, true, (287089/500000)⟩⟩, ⟨.polynomial 83, [98, 18, 3], ⟨39, true, (543643/1000000)⟩⟩, ⟨.polynomial 31, [98, 95, 14], ⟨48, true, (461717/1000000)⟩⟩, ⟨.polynomial 84, [10, 4, 82], ⟨49, true, (540089/1000000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (540089/1000000)⟩, ⟨48, true, (461717/1000000)⟩, ⟨39, true, (543643/1000000)⟩, ⟨35, true, (287089/500000)⟩, ⟨279, true, (291/1000)⟩, ⟨79, true, (709/2500)⟩, ⟨369, true, (65349/250000)⟩, ⟨568, true, (14307/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 85, [22, 97, 7], ⟨58, true, (79583/125000)⟩⟩, ⟨.polynomial 32, [11, 10, 88], ⟨245, true, (477089/1000000)⟩⟩, ⟨.polynomial 86, [22, 96, 19], ⟨124, true, (281743/500000)⟩⟩, ⟨.polynomial 33, [13, 7, 86], ⟨249, true, (12087/20000)⟩⟩, ⟨.polynomial 64, [23, 98, 19], ⟨125, true, (218107/500000)⟩⟩, ⟨.polynomial 36, [34, 94, 92], ⟨345, true, (190377/500000)⟩⟩, ⟨.polynomial 37, [35, 18, 89], ⟨349, true, (249693/500000)⟩⟩, ⟨.polynomial 39, [94, 91, 15], ⟨145, true, (374281/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (374281/1000000)⟩, ⟨349, true, (249693/500000)⟩, ⟨345, true, (190377/500000)⟩, ⟨125, true, (218107/500000)⟩, ⟨249, true, (12087/20000)⟩, ⟨124, true, (281743/500000)⟩, ⟨245, true, (477089/1000000)⟩, ⟨58, true, (79583/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [92, 91, 21], ⟨149, true, (201699/500000)⟩⟩, ⟨.polynomial 41, [10, 89], ⟨248, true, (191883/1000000)⟩⟩, ⟨.polynomial 87, [30, 71], ⟨268, true, (26891/200000)⟩⟩, ⟨.polynomial 65, [71, 57], ⟨139, false, (574439/1000000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (625719/1000000)⟩⟩, ⟨.polynomial 43, [7], ⟨135, false, (309623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [94, 34, 114, 117, 40, 9, 6], ⟨156, true, (26303/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [95, 35, 115, 118, 113, 53, 6], ⟨169, true, (183979/1000000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (183979/1000000)⟩, ⟨156, true, (26303/125000)⟩, ⟨135, false, (309623/500000)⟩, ⟨134, false, (625719/1000000)⟩, ⟨139, false, (574439/1000000)⟩, ⟨268, true, (26891/200000)⟩, ⟨248, true, (191883/1000000)⟩, ⟨149, true, (201699/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨169, true, (183979/1000000)⟩, ⟨156, true, (26303/125000)⟩, ⟨135, false, (309623/500000)⟩, ⟨134, false, (625719/1000000)⟩, ⟨139, false, (574439/1000000)⟩, ⟨268, true, (26891/200000)⟩, ⟨248, true, (191883/1000000)⟩, ⟨149, true, (201699/500000)⟩, ⟨145, true, (374281/1000000)⟩, ⟨349, true, (249693/500000)⟩, ⟨345, true, (190377/500000)⟩, ⟨249, true, (12087/20000)⟩, ⟨124, true, (281743/500000)⟩, ⟨245, true, (477089/1000000)⟩, ⟨58, true, (79583/125000)⟩, ⟨49, true, (540089/1000000)⟩, ⟨48, true, (461717/1000000)⟩, ⟨39, true, (543643/1000000)⟩, ⟨35, true, (287089/500000)⟩, ⟨279, true, (291/1000)⟩, ⟨157, true, (188281/1000000)⟩, ⟨47, true, (163489/1000000)⟩, ⟨379, true, (13227/62500)⟩, ⟨179, true, (108699/500000)⟩, ⟨235, false, (619553/1000000)⟩, ⟨146, true, (235727/1000000)⟩, ⟨256, true, (13517/100000)⟩, ⟨69, true, (189247/1000000)⟩, ⟨56, true, (185989/1000000)⟩, ⟨168, true, (113767/1000000)⟩, ⟨259, true, (202393/1000000)⟩, ⟨139, true, (393453/1000000)⟩, ⟨15, true, (122439/1000000)⟩, ⟨59, true, (120783/1000000)⟩, ⟨347, true, (97377/500000)⟩, ⟨389, true, (82351/500000)⟩, ⟨358, true, (16063/100000)⟩, ⟨234, true, (28349/200000)⟩, ⟨239, true, (32331/100000)⟩, ⟨138, true, (70407/500000)⟩, ⟨235, true, (298567/1000000)⟩, ⟨123, true, (308257/1000000)⟩, ⟨34, true, (225149/500000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨18, false, (33647/50000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 27, 28, 29, 30, 33, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 58, 60, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [60, 75, 27, 84, 42, 37, 9], ⟨346, true, (272531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 76, 28, 85, 19, 41, 44], ⟨356, true, (313927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 31, 80, 82, 87, 43, 79], ⟨236, true, (30687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 73, 79, 0, 16, 13, 11], ⟨456, true, (195983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 74, 80, 1, 15, 13, 11], ⟨469, true, (451453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 75, 81, 2, 24, 27, 28], ⟨679, true, (56427/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 6, 81, 82, 83, 45, 41], ⟨368, true, (28601/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [54, 76, 78, 41, 24, 22, 40], ⟨79, true, (56877/200000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (56877/200000)⟩, ⟨368, true, (28601/250000)⟩, ⟨679, true, (56427/250000)⟩, ⟨469, true, (451453/1000000)⟩, ⟨456, true, (195983/500000)⟩, ⟨236, true, (30687/250000)⟩, ⟨356, true, (313927/1000000)⟩, ⟨346, true, (272531/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [55, 77, 79, 42, 46, 19, 38], ⟨279, true, (9499/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [54, 32, 74, 75, 21, 20], ⟨247, true, (226997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 33, 75, 76, 84, 19], ⟨347, true, (97883/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [56, 34, 76, 77, 14, 15], ⟨137, false, (30883/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [57, 35, 77, 78, 37, 7], ⟨467, true, (133569/1000000)⟩⟩, ⟨.polynomial 0, [95, 94, 12], ⟨34, true, (458531/1000000)⟩⟩, ⟨.polynomial 66, [96, 42, 12], ⟨35, true, (148229/250000)⟩⟩, ⟨.polynomial 88, [36, 7, 80], ⟨49, true, (270437/500000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (270437/500000)⟩, ⟨35, true, (148229/250000)⟩, ⟨34, true, (458531/1000000)⟩, ⟨467, true, (133569/1000000)⟩, ⟨137, false, (30883/62500)⟩, ⟨347, true, (97883/500000)⟩, ⟨247, true, (226997/1000000)⟩, ⟨279, true, (9499/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [13, 92, 86], ⟨123, true, (77187/250000)⟩⟩, ⟨.polynomial 45, [7, 8, 82], ⟨249, true, (124793/200000)⟩⟩, ⟨.polynomial 46, [44, 94, 19], ⟨125, true, (219297/500000)⟩⟩, ⟨.polynomial 47, [95, 24, 48], ⟨128, true, (170611/500000)⟩⟩, ⟨.polynomial 48, [96, 95, 20], ⟨129, true, (369979/1000000)⟩⟩, ⟨.polynomial 49, [10, 92, 90], ⟨345, true, (190883/500000)⟩⟩, ⟨.polynomial 50, [11, 44, 87], ⟨349, true, (250199/500000)⟩⟩, ⟨.polynomial 89, [10, 88, 17], ⟨469, true, (452277/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (452277/1000000)⟩, ⟨349, true, (250199/500000)⟩, ⟨345, true, (190883/500000)⟩, ⟨129, true, (369979/1000000)⟩, ⟨128, true, (170611/500000)⟩, ⟨125, true, (219297/500000)⟩, ⟨249, true, (124793/200000)⟩, ⟨123, true, (77187/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨469, true, (452277/1000000)⟩, ⟨349, true, (250199/500000)⟩, ⟨345, true, (190883/500000)⟩, ⟨129, true, (369979/1000000)⟩, ⟨128, true, (170611/500000)⟩, ⟨125, true, (219297/500000)⟩, ⟨249, true, (124793/200000)⟩, ⟨123, true, (77187/250000)⟩, ⟨49, true, (270437/500000)⟩, ⟨35, true, (148229/250000)⟩, ⟨34, true, (458531/1000000)⟩, ⟨137, false, (30883/62500)⟩, ⟨279, true, (9499/31250)⟩, ⟨368, true, (28601/250000)⟩, ⟨456, true, (195983/500000)⟩, ⟨236, true, (30687/250000)⟩, ⟨356, true, (313927/1000000)⟩, ⟨135, false, (309623/500000)⟩, ⟨134, false, (625719/1000000)⟩, ⟨139, false, (574439/1000000)⟩, ⟨268, true, (26891/200000)⟩, ⟨248, true, (191883/1000000)⟩, ⟨149, true, (201699/500000)⟩, ⟨145, true, (374281/1000000)⟩, ⟨124, true, (281743/500000)⟩, ⟨58, true, (79583/125000)⟩, ⟨48, true, (461717/1000000)⟩, ⟨157, true, (188281/1000000)⟩, ⟨235, false, (619553/1000000)⟩, ⟨139, true, (393453/1000000)⟩, ⟨15, true, (122439/1000000)⟩, ⟨358, true, (16063/100000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨124, false, (15903175597/20000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 36, 38, 40, 44, 48, 55, 56, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 4, [7, 21, 65, 24, 39], ⟨234, true, (74849/500000)⟩⟩, ⟨.polynomial 90, [74, 32, 10, 66, 29], ⟨38, true, (113113/1000000)⟩⟩, ⟨.polynomial 51, [1, 62, 9, 4, 20], ⟨235, true, (7803/25000)⟩⟩, ⟨.polynomial 52, [2, 32, 10, 4, 21], ⟨239, true, (341041/1000000)⟩⟩, ⟨.polynomial 91, [11, 35, 69, 64, 32], ⟨138, true, (15769/100000)⟩⟩, ⟨.polynomial 9, [7, 0, 66, 65, 23], ⟨358, true, (173087/1000000)⟩⟩, ⟨.polynomial 69, [67, 35, 7, 1, 24], ⟨389, true, (36917/200000)⟩⟩, ⟨.polynomial 11, [69, 60, 8, 61, 41], ⟨347, true, (195963/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (195963/1000000)⟩, ⟨389, true, (36917/200000)⟩, ⟨358, true, (173087/1000000)⟩, ⟨138, true, (15769/100000)⟩, ⟨239, true, (341041/1000000)⟩, ⟨235, true, (7803/25000)⟩, ⟨38, true, (113113/1000000)⟩, ⟨234, true, (74849/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [17, 60, 38, 40, 25], ⟨59, true, (32281/250000)⟩⟩, ⟨.polynomial 92, [34, 64, 0, 65, 56], ⟨589, true, (20813/200000)⟩⟩, ⟨.polynomial 15, [81, 32, 77, 72, 29], ⟨14, true, (139067/500000)⟩⟩, ⟨.polynomial 16, [82, 63, 78, 71, 30], ⟨15, true, (128909/1000000)⟩⟩, ⟨.polynomial 71, [8, 34, 15, 13, 52], ⟨139, true, (408741/1000000)⟩⟩, ⟨.polynomial 19, [16, 64, 25, 65, 46], ⟨259, true, (21431/100000)⟩⟩, ⟨.polynomial 20, [78, 22, 77, 3, 17, 83, 64], ⟨169, true, (184953/1000000)⟩⟩, ⟨.polynomial 56, [17, 83, 38, 85, 75, 84, 33], ⟨56, true, (189247/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (189247/1000000)⟩, ⟨169, true, (184953/1000000)⟩, ⟨259, true, (21431/100000)⟩, ⟨139, true, (408741/1000000)⟩, ⟨15, true, (128909/1000000)⟩, ⟨14, true, (139067/500000)⟩, ⟨589, true, (20813/200000)⟩, ⟨59, true, (32281/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [38, 86, 3, 85, 17, 84, 34], ⟨69, true, (195081/1000000)⟩⟩, ⟨.polynomial 93, [35, 60, 39, 15, 4, 43, 18], ⟨18, false, (620669/1000000)⟩⟩, ⟨.polynomial 72, [80, 81, 40, 33, 19, 82, 37], ⟨246, true, (12471/50000)⟩⟩, ⟨.polynomial 60, [42, 82, 71, 0, 74, 83, 53], ⟨256, true, (34827/250000)⟩⟩, ⟨.polynomial 94, [22, 24, 43, 85, 80, 41, 38], ⟨258, true, (422433/1000000)⟩⟩, ⟨.polynomial 61, [43, 86, 8, 42, 22, 25, 39], ⟨289, true, (229091/500000)⟩⟩, ⟨.polynomial 23, [32, 85, 91, 18, 92, 28, 70], ⟨346, true, (279467/1000000)⟩⟩, ⟨.polynomial 73, [12, 86, 91, 29, 92, 26, 71], ⟨146, true, (249733/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (249733/1000000)⟩, ⟨346, true, (279467/1000000)⟩, ⟨289, true, (229091/500000)⟩, ⟨258, true, (422433/1000000)⟩, ⟨256, true, (34827/250000)⟩, ⟨246, true, (12471/50000)⟩, ⟨18, false, (620669/1000000)⟩, ⟨69, true, (195081/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [93, 2, 90, 30, 50, 87, 72], ⟨468, true, (30309/100000)⟩⟩, ⟨.polynomial 74, [13, 88, 93, 11, 9, 28, 73], ⟨156, true, (13449/62500)⟩⟩, ⟨.polynomial 75, [66, 43, 50, 58, 29, 28, 48], ⟨235, false, (289349/500000)⟩⟩, ⟨.polynomial 25, [81, 59, 80, 87, 49, 86, 63], ⟨179, true, (8729/40000)⟩⟩, ⟨.polynomial 26, [87, 50, 79, 90, 60, 82, 63], ⟨379, true, (53111/250000)⟩⟩, ⟨.polynomial 76, [38, 83, 17, 21, 100, 86, 46], ⟨47, true, (8587/50000)⟩⟩, ⟨.polynomial 77, [27, 84, 35, 22, 37, 87, 47], ⟨247, true, (116019/500000)⟩⟩, ⟨.polynomial 28, [30, 58, 55, 90, 38, 88, 49], ⟨257, true, (174683/1000000)⟩⟩]
def state29 : List Endpoint := [⟨257, true, (174683/1000000)⟩, ⟨247, true, (116019/500000)⟩, ⟨47, true, (8587/50000)⟩, ⟨379, true, (53111/250000)⟩, ⟨179, true, (8729/40000)⟩, ⟨235, false, (289349/500000)⟩, ⟨156, true, (13449/62500)⟩, ⟨468, true, (30309/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [56, 83, 54, 0, 35, 89, 72], ⟨157, true, (99603/500000)⟩⟩, ⟨.polynomial 95, [27, 97, 12, 91, 98, 7, 6], ⟨168, true, (32571/250000)⟩⟩, ⟨.polynomial 79, [36, 0, 57, 47, 94, 9, 52], ⟨568, true, (199233/500000)⟩⟩, ⟨.polynomial 80, [34, 20, 97, 98, 42, 35, 76], ⟨369, true, (13491/50000)⟩⟩, ⟨.polynomial 81, [46, 8, 25, 7, 107, 89, 54], ⟨79, true, (36977/125000)⟩⟩, ⟨.polynomial 63, [34, 9, 42, 8, 44, 88, 54], ⟨279, true, (76707/250000)⟩⟩, ⟨.polynomial 30, [108, 107, 15], ⟨34, true, (465467/1000000)⟩⟩, ⟨.polynomial 82, [109, 23, 55], ⟨35, true, (298087/500000)⟩⟩]
def state30 : List Endpoint := [⟨35, true, (298087/500000)⟩, ⟨34, true, (465467/1000000)⟩, ⟨279, true, (76707/250000)⟩, ⟨79, true, (36977/125000)⟩, ⟨369, true, (13491/50000)⟩, ⟨568, true, (199233/500000)⟩, ⟨168, true, (32571/250000)⟩, ⟨157, true, (99603/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨35, true, (298087/500000)⟩, ⟨34, true, (465467/1000000)⟩, ⟨279, true, (76707/250000)⟩, ⟨79, true, (36977/125000)⟩, ⟨369, true, (13491/50000)⟩, ⟨568, true, (199233/500000)⟩, ⟨168, true, (32571/250000)⟩, ⟨157, true, (99603/500000)⟩, ⟨257, true, (174683/1000000)⟩, ⟨247, true, (116019/500000)⟩, ⟨47, true, (8587/50000)⟩, ⟨379, true, (53111/250000)⟩, ⟨179, true, (8729/40000)⟩, ⟨235, false, (289349/500000)⟩, ⟨468, true, (30309/100000)⟩, ⟨146, true, (249733/1000000)⟩, ⟨289, true, (229091/500000)⟩, ⟨256, true, (34827/250000)⟩, ⟨246, true, (12471/50000)⟩, ⟨18, false, (620669/1000000)⟩, ⟨69, true, (195081/1000000)⟩, ⟨56, true, (189247/1000000)⟩, ⟨169, true, (184953/1000000)⟩, ⟨259, true, (21431/100000)⟩, ⟨139, true, (408741/1000000)⟩, ⟨15, true, (128909/1000000)⟩, ⟨14, true, (139067/500000)⟩, ⟨589, true, (20813/200000)⟩, ⟨59, true, (32281/250000)⟩, ⟨347, true, (195963/1000000)⟩, ⟨389, true, (36917/200000)⟩, ⟨358, true, (173087/1000000)⟩, ⟨138, true, (15769/100000)⟩, ⟨239, true, (341041/1000000)⟩, ⟨235, true, (7803/25000)⟩, ⟨234, true, (74849/500000)⟩, ⟨123, true, (77187/250000)⟩, ⟨137, false, (30883/62500)⟩, ⟨456, true, (195983/500000)⟩, ⟨268, true, (26891/200000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 47, 51, 54, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 83, [76, 20, 4], ⟨39, true, (557901/1000000)⟩⟩, ⟨.polynomial 31, [76, 73, 15], ⟨48, true, (48909/100000)⟩⟩, ⟨.polynomial 84, [12, 5, 62], ⟨49, true, (140139/250000)⟩⟩, ⟨.polynomial 96, [1, 0, 53], ⟨489, true, (89377/500000)⟩⟩, ⟨.polynomial 85, [25, 76, 9], ⟨58, true, (680713/1000000)⟩⟩, ⟨.polynomial 85, [26, 56, 77], ⟨568, false, (117729/200000)⟩⟩, ⟨.polynomial 86, [24, 76, 21], ⟨124, true, (592153/1000000)⟩⟩, ⟨.polynomial 33, [16, 9, 67], ⟨249, true, (315933/500000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (315933/500000)⟩, ⟨124, true, (592153/1000000)⟩, ⟨568, false, (117729/200000)⟩, ⟨58, true, (680713/1000000)⟩, ⟨489, true, (89377/500000)⟩, ⟨49, true, (140139/250000)⟩, ⟨48, true, (48909/100000)⟩, ⟨39, true, (557901/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [78, 47, 14], ⟨128, true, (357739/1000000)⟩⟩, ⟨.polynomial 35, [79, 78, 31], ⟨129, true, (370953/1000000)⟩⟩, ⟨.polynomial 36, [39, 75, 73], ⟨345, true, (381963/1000000)⟩⟩, ⟨.polynomial 37, [40, 22, 71], ⟨349, true, (501407/1000000)⟩⟩, ⟨.polynomial 39, [75, 73, 19], ⟨145, true, (192603/500000)⟩⟩, ⟨.polynomial 97, [51, 27, 7], ⟨458, true, (106411/1000000)⟩⟩, ⟨.polynomial 40, [75, 74, 26], ⟨149, true, (16169/40000)⟩⟩, ⟨.polynomial 41, [13, 72], ⟨248, true, (101629/500000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (101629/500000)⟩, ⟨149, true, (16169/40000)⟩, ⟨458, true, (106411/1000000)⟩, ⟨145, true, (192603/500000)⟩, ⟨349, true, (501407/1000000)⟩, ⟨345, true, (381963/1000000)⟩, ⟨129, true, (370953/1000000)⟩, ⟨128, true, (357739/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [57, 53], ⟨139, false, (282853/500000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (307397/500000)⟩⟩, ⟨.polynomial 43, [7], ⟨135, false, (618037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [74, 88, 39, 97, 20, 54, 7], ⟨346, true, (8773/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 40, 98, 20, 54, 60], ⟨356, true, (325007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [72, 26, 93, 42, 71, 48], ⟨689, false, (577533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 28, 94, 96, 101, 58, 93], ⟨236, true, (125327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 87, 93, 0, 15, 11, 8], ⟨469, true, (57099/125000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (57099/125000)⟩, ⟨236, true, (125327/1000000)⟩, ⟨689, false, (577533/1000000)⟩, ⟨356, true, (325007/1000000)⟩, ⟨346, true, (8773/31250)⟩, ⟨135, false, (618037/1000000)⟩, ⟨134, false, (307397/500000)⟩, ⟨139, false, (282853/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 88, 94, 1, 26, 35, 36], ⟨679, true, (228979/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [71, 47, 94, 95, 16, 41], ⟨268, true, (146129/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [72, 48, 95, 96, 97, 58, 56], ⟨368, true, (30247/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [71, 90, 92, 56, 26, 24, 55], ⟨79, true, (296231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 91, 93, 57, 61, 20, 51], ⟨279, true, (64009/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [71, 41, 89, 90, 22, 21], ⟨247, true, (237917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [72, 42, 90, 91, 78, 20], ⟨279, false, (410497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [73, 43, 91, 92, 99, 19], ⟨347, true, (196159/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (196159/1000000)⟩, ⟨279, false, (410497/1000000)⟩, ⟨247, true, (237917/1000000)⟩, ⟨279, true, (64009/200000)⟩, ⟨79, true, (296231/1000000)⟩, ⟨368, true, (30247/250000)⟩, ⟨268, true, (146129/1000000)⟩, ⟨679, true, (228979/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (196159/1000000)⟩, ⟨279, false, (410497/1000000)⟩, ⟨247, true, (237917/1000000)⟩, ⟨279, true, (64009/200000)⟩, ⟨79, true, (296231/1000000)⟩, ⟨368, true, (30247/250000)⟩, ⟨268, true, (146129/1000000)⟩, ⟨679, true, (228979/1000000)⟩, ⟨469, true, (57099/125000)⟩, ⟨236, true, (125327/1000000)⟩, ⟨689, false, (577533/1000000)⟩, ⟨356, true, (325007/1000000)⟩, ⟨346, true, (8773/31250)⟩, ⟨135, false, (618037/1000000)⟩, ⟨134, false, (307397/500000)⟩, ⟨139, false, (282853/500000)⟩, ⟨248, true, (101629/500000)⟩, ⟨149, true, (16169/40000)⟩, ⟨458, true, (106411/1000000)⟩, ⟨145, true, (192603/500000)⟩, ⟨129, true, (370953/1000000)⟩, ⟨124, true, (592153/1000000)⟩, ⟨58, true, (680713/1000000)⟩, ⟨489, true, (89377/500000)⟩, ⟨48, true, (48909/100000)⟩, ⟨168, true, (32571/250000)⟩, ⟨157, true, (99603/500000)⟩, ⟨257, true, (174683/1000000)⟩, ⟨47, true, (8587/50000)⟩, ⟨379, true, (53111/250000)⟩, ⟨179, true, (8729/40000)⟩, ⟨235, false, (289349/500000)⟩, ⟨146, true, (249733/1000000)⟩, ⟨256, true, (34827/250000)⟩, ⟨56, true, (189247/1000000)⟩, ⟨139, true, (408741/1000000)⟩, ⟨15, true, (128909/1000000)⟩, ⟨14, true, (139067/500000)⟩, ⟨358, true, (173087/1000000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨45, false, (136872387239/200000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 27, 28, 30, 38, 39, 40, 42, 43, 44, 45, 47, 49, 53, 56, 57, 58, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [41, 30, 59, 60, 14, 15], ⟨137, false, (485753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [42, 31, 60, 61, 33, 9], ⟨467, true, (13733/100000)⟩⟩, ⟨.polynomial 0, [77, 76, 14], ⟨34, true, (29171/62500)⟩⟩, ⟨.polynomial 66, [78, 37, 14], ⟨35, true, (303627/500000)⟩⟩, ⟨.polynomial 88, [32, 8, 63], ⟨49, true, (560971/1000000)⟩⟩, ⟨.polynomial 44, [14, 74, 68], ⟨123, true, (311327/1000000)⟩⟩, ⟨.polynomial 45, [8, 9, 65], ⟨249, true, (325481/500000)⟩⟩, ⟨.polynomial 47, [76, 13, 32], ⟨128, true, (369413/1000000)⟩⟩]
def state35 : List Endpoint := [⟨128, true, (369413/1000000)⟩, ⟨249, true, (325481/500000)⟩, ⟨123, true, (311327/1000000)⟩, ⟨49, true, (560971/1000000)⟩, ⟨35, true, (303627/500000)⟩, ⟨34, true, (29171/62500)⟩, ⟨467, true, (13733/100000)⟩, ⟨137, false, (485753/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [8, 72, 70], ⟨345, true, (382159/1000000)⟩⟩, ⟨.polynomial 50, [9, 38, 68], ⟨349, true, (501603/1000000)⟩⟩, ⟨.polynomial 89, [8, 69, 17], ⟨469, true, (459309/1000000)⟩⟩, ⟨.polynomial 4, [5, 27, 81, 32, 57], ⟨234, true, (39671/250000)⟩⟩, ⟨.polynomial 90, [90, 50, 8, 82, 43], ⟨38, true, (25081/200000)⟩⟩, ⟨.polynomial 51, [1, 78, 7, 4, 27], ⟨235, true, (327027/1000000)⟩⟩, ⟨.polynomial 52, [2, 49, 8, 4, 28], ⟨239, true, (359507/1000000)⟩⟩, ⟨.polynomial 91, [9, 53, 85, 80, 46], ⟨138, true, (2203/12500)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (2203/12500)⟩, ⟨239, true, (359507/1000000)⟩, ⟨235, true, (327027/1000000)⟩, ⟨38, true, (25081/200000)⟩, ⟨234, true, (39671/250000)⟩, ⟨469, true, (459309/1000000)⟩, ⟨349, true, (501603/1000000)⟩, ⟨345, true, (382159/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 9, [7, 0, 82, 81, 30], ⟨358, true, (93897/500000)⟩⟩, ⟨.polynomial 69, [83, 52, 7, 1, 31], ⟨389, true, (102811/500000)⟩⟩, ⟨.polynomial 98, [55, 41, 42, 35, 69], ⟨148, true, (80771/250000)⟩⟩, ⟨.polynomial 10, [40, 78, 12, 79, 60], ⟨247, true, (241629/1000000)⟩⟩, ⟨.polynomial 11, [87, 79, 10, 80, 61], ⟨347, true, (196197/1000000)⟩⟩, ⟨.polynomial 70, [17, 79, 57, 60, 34], ⟨59, true, (16707/125000)⟩⟩, ⟨.polynomial 92, [44, 83, 0, 40, 75], ⟨589, true, (56643/500000)⟩⟩, ⟨.polynomial 15, [99, 40, 95, 90, 38], ⟨14, true, (70709/250000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (70709/250000)⟩, ⟨589, true, (56643/500000)⟩, ⟨59, true, (16707/125000)⟩, ⟨347, true, (196197/1000000)⟩, ⟨247, true, (241629/1000000)⟩, ⟨148, true, (80771/250000)⟩, ⟨389, true, (102811/500000)⟩, ⟨358, true, (93897/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 16, [100, 82, 96, 89, 39], ⟨15, true, (130899/1000000)⟩⟩, ⟨.polynomial 18, [5, 82, 52, 84, 26], ⟨457, true, (94317/1000000)⟩⟩, ⟨.polynomial 71, [11, 43, 46, 16, 73], ⟨139, true, (52467/125000)⟩⟩, ⟨.polynomial 19, [47, 84, 30, 85, 67], ⟨259, true, (54933/250000)⟩⟩, ⟨.polynomial 20, [97, 23, 96, 4, 48, 102, 84], ⟨169, true, (188963/1000000)⟩⟩, ⟨.polynomial 56, [20, 102, 48, 104, 94, 103, 43], ⟨56, true, (97161/500000)⟩⟩, ⟨.polynomial 57, [47, 105, 3, 104, 20, 103, 44], ⟨69, true, (100259/500000)⟩⟩, ⟨.polynomial 93, [45, 80, 48, 18, 4, 55, 21], ⟨18, false, (139273/250000)⟩⟩]
def state38 : List Endpoint := [⟨18, false, (139273/250000)⟩, ⟨69, true, (100259/500000)⟩, ⟨56, true, (97161/500000)⟩, ⟨169, true, (188963/1000000)⟩, ⟨259, true, (54933/250000)⟩, ⟨139, true, (52467/125000)⟩, ⟨457, true, (94317/1000000)⟩, ⟨15, true, (130899/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [23, 101, 51, 41, 99, 65, 45], ⟨246, true, (250073/1000000)⟩⟩, ⟨.polynomial 99, [14, 42, 17, 0, 99, 102, 47], ⟨268, true, (2369/15625)⟩⟩, ⟨.polynomial 72, [101, 102, 51, 43, 24, 103, 49], ⟨246, true, (25549/100000)⟩⟩, ⟨.polynomial 60, [54, 103, 93, 0, 96, 104, 76], ⟨256, true, (142611/1000000)⟩⟩, ⟨.polynomial 94, [27, 28, 55, 106, 101, 52, 50], ⟨258, true, (91781/200000)⟩⟩, ⟨.polynomial 61, [54, 107, 10, 53, 27, 29, 51], ⟨289, true, (125329/250000)⟩⟩, ⟨.polynomial 23, [35, 106, 112, 23, 113, 31, 92], ⟨346, true, (290003/1000000)⟩⟩, ⟨.polynomial 73, [15, 107, 112, 32, 113, 59, 93], ⟨146, true, (256147/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (256147/1000000)⟩, ⟨346, true, (290003/1000000)⟩, ⟨289, true, (125329/250000)⟩, ⟨258, true, (91781/200000)⟩, ⟨256, true, (142611/1000000)⟩, ⟨246, true, (25549/100000)⟩, ⟨268, true, (2369/15625)⟩, ⟨246, true, (250073/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨146, true, (256147/1000000)⟩, ⟨346, true, (290003/1000000)⟩, ⟨289, true, (125329/250000)⟩, ⟨258, true, (91781/200000)⟩, ⟨256, true, (142611/1000000)⟩, ⟨246, true, (25549/100000)⟩, ⟨268, true, (2369/15625)⟩, ⟨18, false, (139273/250000)⟩, ⟨69, true, (100259/500000)⟩, ⟨56, true, (97161/500000)⟩, ⟨169, true, (188963/1000000)⟩, ⟨259, true, (54933/250000)⟩, ⟨139, true, (52467/125000)⟩, ⟨457, true, (94317/1000000)⟩, ⟨15, true, (130899/1000000)⟩, ⟨14, true, (70709/250000)⟩, ⟨589, true, (56643/500000)⟩, ⟨347, true, (196197/1000000)⟩, ⟨247, true, (241629/1000000)⟩, ⟨389, true, (102811/500000)⟩, ⟨358, true, (93897/500000)⟩, ⟨138, true, (2203/12500)⟩, ⟨239, true, (359507/1000000)⟩, ⟨235, true, (327027/1000000)⟩, ⟨38, true, (25081/200000)⟩, ⟨234, true, (39671/250000)⟩, ⟨469, true, (459309/1000000)⟩, ⟨345, true, (382159/1000000)⟩, ⟨249, true, (325481/500000)⟩, ⟨123, true, (311327/1000000)⟩, ⟨35, true, (303627/500000)⟩, ⟨34, true, (29171/62500)⟩, ⟨137, false, (485753/1000000)⟩, ⟨279, true, (64009/200000)⟩, ⟨368, true, (30247/250000)⟩, ⟨689, false, (577533/1000000)⟩, ⟨356, true, (325007/1000000)⟩, ⟨135, false, (618037/1000000)⟩, ⟨134, false, (307397/500000)⟩, ⟨149, true, (16169/40000)⟩, ⟨145, true, (192603/500000)⟩, ⟨129, true, (370953/1000000)⟩, ⟨124, true, (592153/1000000)⟩, ⟨489, true, (89377/500000)⟩, ⟨48, true, (48909/100000)⟩, ⟨157, true, (99603/500000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨123, false, (2244766303/3906250000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 39, 43, 45, 50, 51, 53, 54, 57, 59, 60, 61, 63, 64, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [79, 2, 76, 28, 44, 73, 60], ⟨468, true, (40279/125000)⟩⟩, ⟨.polynomial 74, [15, 74, 79, 12, 10, 42, 61], ⟨156, true, (110501/500000)⟩⟩, ⟨.polynomial 75, [56, 39, 44, 48, 43, 29, 41], ⟨235, false, (559497/1000000)⟩⟩, ⟨.polynomial 25, [69, 49, 68, 73, 42, 72, 53], ⟨179, true, (43677/200000)⟩⟩, ⟨.polynomial 100, [39, 42, 3, 16, 47, 72, 30], ⟨138, false, (442377/1000000)⟩⟩, ⟨.polynomial 26, [74, 44, 68, 77, 51, 71, 54], ⟨379, true, (212601/1000000)⟩⟩, ⟨.polynomial 76, [36, 72, 20, 23, 87, 19, 43], ⟨47, true, (175509/1000000)⟩⟩, ⟨.polynomial 28, [32, 52, 49, 76, 36, 20, 45], ⟨257, true, (188753/1000000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (188753/1000000)⟩, ⟨47, true, (175509/1000000)⟩, ⟨379, true, (212601/1000000)⟩, ⟨138, false, (442377/1000000)⟩, ⟨179, true, (43677/200000)⟩, ⟨235, false, (559497/1000000)⟩, ⟨156, true, (110501/500000)⟩, ⟨468, true, (40279/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [50, 71, 47, 0, 49, 21, 62], ⟨157, true, (210703/1000000)⟩⟩, ⟨.polynomial 95, [29, 83, 12, 77, 84, 7, 6], ⟨168, true, (144229/1000000)⟩⟩, ⟨.polynomial 79, [37, 0, 50, 44, 80, 9, 48], ⟨568, true, (436561/1000000)⟩⟩, ⟨.polynomial 81, [42, 7, 26, 5, 92, 76, 49], ⟨79, true, (305803/1000000)⟩⟩, ⟨.polynomial 82, [92, 21, 48], ⟨35, true, (612329/1000000)⟩⟩, ⟨.polynomial 31, [92, 89, 12], ⟨48, true, (63529/125000)⟩⟩, ⟨.polynomial 84, [7, 2, 79], ⟨49, true, (71789/125000)⟩⟩, ⟨.polynomial 96, [1, 0, 71], ⟨489, true, (52913/250000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (52913/250000)⟩, ⟨49, true, (71789/125000)⟩, ⟨48, true, (63529/125000)⟩, ⟨35, true, (612329/1000000)⟩, ⟨79, true, (305803/1000000)⟩, ⟨568, true, (436561/1000000)⟩, ⟨168, true, (144229/1000000)⟩, ⟨157, true, (210703/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 85, [25, 73, 92], ⟨568, false, (58357/100000)⟩⟩, ⟨.polynomial 101, [95, 93, 7], ⟨18, true, (330229/1000000)⟩⟩, ⟨.polynomial 86, [23, 92, 18], ⟨124, true, (604637/1000000)⟩⟩, ⟨.polynomial 33, [37, 52, 84], ⟨249, true, (327337/500000)⟩⟩, ⟨.polynomial 34, [94, 26, 10], ⟨128, true, (77769/200000)⟩⟩, ⟨.polynomial 35, [95, 94, 31], ⟨129, true, (374963/1000000)⟩⟩, ⟨.polynomial 36, [39, 91, 35], ⟨345, true, (191757/500000)⟩⟩, ⟨.polynomial 37, [40, 17, 88], ⟨349, true, (250899/500000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (250899/500000)⟩, ⟨345, true, (191757/500000)⟩, ⟨129, true, (374963/1000000)⟩, ⟨128, true, (77769/200000)⟩, ⟨249, true, (327337/500000)⟩, ⟨124, true, (604637/1000000)⟩, ⟨18, true, (330229/1000000)⟩, ⟨568, false, (58357/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [37, 90, 15], ⟨145, true, (19901/50000)⟩⟩, ⟨.polynomial 40, [91, 90, 21], ⟨149, true, (80877/200000)⟩⟩, ⟨.polynomial 41, [12, 88], ⟨248, true, (105607/500000)⟩⟩, ⟨.polynomial 65, [39, 59], ⟨179, true, (220431/1000000)⟩⟩, ⟨.polynomial 65, [75, 60], ⟨139, false, (556887/1000000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (30099/50000)⟩⟩, ⟨.polynomial 43, [7], ⟨135, false, (308243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 104, 39, 113, 18, 54, 77], ⟨356, true, (67149/200000)⟩⟩]
def state43 : List Endpoint := [⟨356, true, (67149/200000)⟩, ⟨135, false, (308243/500000)⟩, ⟨134, false, (30099/50000)⟩, ⟨139, false, (556887/1000000)⟩, ⟨179, true, (220431/1000000)⟩, ⟨248, true, (105607/500000)⟩, ⟨149, true, (80877/200000)⟩, ⟨145, true, (19901/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [89, 21, 108, 41, 19, 56], ⟨36, true, (9337/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [90, 22, 109, 42, 89, 49], ⟨689, false, (571473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 24, 110, 112, 117, 63, 109], ⟨236, true, (129447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [90, 103, 109, 0, 15, 11, 9], ⟨469, true, (92131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 104, 110, 1, 69, 30, 8], ⟨679, true, (28969/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [89, 47, 110, 111, 16, 39], ⟨268, true, (6377/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [90, 48, 111, 112, 113, 59, 57], ⟨368, true, (64039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [89, 52, 108, 56, 120, 54, 53], ⟨17, true, (189593/1000000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (189593/1000000)⟩, ⟨368, true, (64039/500000)⟩, ⟨268, true, (6377/40000)⟩, ⟨679, true, (28969/125000)⟩, ⟨469, true, (92131/200000)⟩, ⟨236, true, (129447/1000000)⟩, ⟨689, false, (571473/1000000)⟩, ⟨36, true, (9337/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨17, true, (189593/1000000)⟩, ⟨368, true, (64039/500000)⟩, ⟨268, true, (6377/40000)⟩, ⟨679, true, (28969/125000)⟩, ⟨469, true, (92131/200000)⟩, ⟨236, true, (129447/1000000)⟩, ⟨689, false, (571473/1000000)⟩, ⟨36, true, (9337/100000)⟩, ⟨356, true, (67149/200000)⟩, ⟨135, false, (308243/500000)⟩, ⟨134, false, (30099/50000)⟩, ⟨139, false, (556887/1000000)⟩, ⟨179, true, (220431/1000000)⟩, ⟨248, true, (105607/500000)⟩, ⟨145, true, (19901/50000)⟩, ⟨349, true, (250899/500000)⟩, ⟨129, true, (374963/1000000)⟩, ⟨249, true, (327337/500000)⟩, ⟨124, true, (604637/1000000)⟩, ⟨18, true, (330229/1000000)⟩, ⟨568, false, (58357/100000)⟩, ⟨489, true, (52913/250000)⟩, ⟨49, true, (71789/125000)⟩, ⟨48, true, (63529/125000)⟩, ⟨168, true, (144229/1000000)⟩, ⟨157, true, (210703/1000000)⟩, ⟨257, true, (188753/1000000)⟩, ⟨379, true, (212601/1000000)⟩, ⟨138, false, (442377/1000000)⟩, ⟨235, false, (559497/1000000)⟩, ⟨146, true, (256147/1000000)⟩, ⟨346, true, (290003/1000000)⟩, ⟨256, true, (142611/1000000)⟩, ⟨246, true, (25549/100000)⟩, ⟨69, true, (100259/500000)⟩, ⟨56, true, (97161/500000)⟩, ⟨259, true, (54933/250000)⟩, ⟨139, true, (52467/125000)⟩, ⟨457, true, (94317/1000000)⟩, ⟨15, true, (130899/1000000)⟩, ⟨347, true, (196197/1000000)⟩, ⟨358, true, (93897/500000)⟩, ⟨239, true, (359507/1000000)⟩, ⟨359, true, (202703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨345, false, (11968241059/25000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨128, false, (745819111069/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (50777744539/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 34, 35, 37, 40, 41, 44, 45, 48, 49, 51, 52, 53, 54, 57, 60, 62, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122, 123] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [47, 38, 65, 40, 5, 33, 32], ⟨267, true, (159327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [48, 39, 66, 41, 43, 18, 37], ⟨279, true, (331763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [47, 14, 63, 64, 77, 76, 36], ⟨67, true, (56949/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [48, 15, 64, 65, 21, 20], ⟨247, true, (244777/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [49, 16, 65, 66, 55, 20], ⟨279, false, (409717/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [50, 17, 66, 67, 73, 20], ⟨347, true, (39247/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [51, 18, 67, 68, 16, 17], ⟨137, false, (238103/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,5, false⟩, [52, 19, 68, 69, 21, 70], ⟨457, true, (95441/1000000)⟩⟩]
def state45 : List Endpoint := [⟨457, true, (95441/1000000)⟩, ⟨137, false, (238103/500000)⟩, ⟨347, true, (39247/200000)⟩, ⟨279, false, (409717/1000000)⟩, ⟨247, true, (244777/1000000)⟩, ⟨67, true, (56949/500000)⟩, ⟨279, true, (331763/1000000)⟩, ⟨267, true, (159327/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [53, 20, 69, 70, 38, 12], ⟨467, true, (139327/1000000)⟩⟩, ⟨.polynomial 0, [16, 84, 40], ⟨34, true, (476373/1000000)⟩⟩, ⟨.polynomial 66, [17, 45, 18], ⟨35, true, (623437/1000000)⟩⟩, ⟨.polynomial 102, [18, 85, 75], ⟨13, true, (27937/100000)⟩⟩, ⟨.polynomial 44, [17, 82, 76], ⟨123, true, (315447/1000000)⟩⟩, ⟨.polynomial 45, [9, 11, 74], ⟨249, true, (33477/50000)⟩⟩, ⟨.polynomial 47, [84, 16, 38], ⟨128, true, (198327/500000)⟩⟩, ⟨.polynomial 49, [9, 80, 7], ⟨345, true, (96169/250000)⟩⟩]
def state46 : List Endpoint := [⟨345, true, (96169/250000)⟩, ⟨128, true, (198327/500000)⟩, ⟨249, true, (33477/50000)⟩, ⟨123, true, (315447/1000000)⟩, ⟨13, true, (27937/100000)⟩, ⟨35, true, (623437/1000000)⟩, ⟨34, true, (476373/1000000)⟩, ⟨467, true, (139327/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [10, 43, 77], ⟨349, true, (125459/250000)⟩⟩, ⟨.polynomial 2, [9, 79, 42], ⟨145, true, (49893/125000)⟩⟩, ⟨.polynomial 3, [80, 79, 30], ⟨149, true, (406431/1000000)⟩⟩, ⟨.polynomial 89, [10, 80, 22], ⟨469, true, (464079/1000000)⟩⟩, ⟨.polynomial 4, [7, 33, 91, 38, 70], ⟨234, true, (164729/1000000)⟩⟩, ⟨.polynomial 90, [98, 62, 10, 92, 50], ⟨38, true, (134843/1000000)⟩⟩, ⟨.polynomial 51, [1, 88, 9, 6, 32], ⟨235, true, (85779/250000)⟩⟩, ⟨.polynomial 8, [10, 90, 94, 91, 51], ⟨234, true, (21633/125000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (21633/125000)⟩, ⟨235, true, (85779/250000)⟩, ⟨38, true, (134843/1000000)⟩, ⟨234, true, (164729/1000000)⟩, ⟨469, true, (464079/1000000)⟩, ⟨149, true, (406431/1000000)⟩, ⟨145, true, (49893/125000)⟩, ⟨349, true, (125459/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [0, 61, 11, 7, 34], ⟨239, true, (9591/25000)⟩⟩, ⟨.polynomial 91, [12, 66, 96, 91, 54], ⟨138, true, (38371/200000)⟩⟩, ⟨.polynomial 9, [10, 0, 93, 92, 36], ⟨358, true, (202507/1000000)⟩⟩, ⟨.polynomial 69, [94, 64, 10, 1, 37], ⟨389, true, (224783/1000000)⟩⟩, ⟨.polynomial 10, [46, 89, 14, 90, 73], ⟨247, true, (123833/500000)⟩⟩, ⟨.polynomial 11, [97, 90, 12, 91, 74], ⟨347, true, (98121/500000)⟩⟩, ⟨.polynomial 70, [19, 90, 69, 73, 39], ⟨59, true, (2142/15625)⟩⟩, ⟨.polynomial 53, [19, 13, 70, 99, 40], ⟨14, true, (144347/500000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (144347/500000)⟩, ⟨59, true, (2142/15625)⟩, ⟨347, true, (98121/500000)⟩, ⟨247, true, (123833/500000)⟩, ⟨389, true, (224783/1000000)⟩, ⟨358, true, (202507/1000000)⟩, ⟨138, true, (38371/200000)⟩, ⟨239, true, (9591/25000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [0, 92, 105, 14, 77], ⟨15, true, (133697/1000000)⟩⟩, ⟨.polynomial 103, [68, 34, 105, 41, 53], ⟨36, true, (48077/500000)⟩⟩, ⟨.polynomial 18, [5, 93, 60, 95, 29], ⟨457, true, (4953/50000)⟩⟩, ⟨.polynomial 71, [10, 16, 51, 18, 86], ⟨139, true, (435821/1000000)⟩⟩, ⟨.polynomial 19, [52, 95, 34, 96, 80], ⟨259, true, (112367/500000)⟩⟩, ⟨.polynomial 104, [1, 96, 64, 97, 81], ⟨359, true, (206193/1000000)⟩⟩, ⟨.polynomial 20, [108, 60, 107, 6, 54, 113, 96], ⟨169, true, (192573/1000000)⟩⟩, ⟨.polynomial 56, [23, 113, 21, 5, 105, 114, 49], ⟨56, true, (50773/250000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (50773/250000)⟩, ⟨169, true, (192573/1000000)⟩, ⟨359, true, (206193/1000000)⟩, ⟨259, true, (112367/500000)⟩, ⟨139, true, (435821/1000000)⟩, ⟨457, true, (4953/50000)⟩, ⟨36, true, (48077/500000)⟩, ⟨15, true, (133697/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨56, true, (50773/250000)⟩, ⟨169, true, (192573/1000000)⟩, ⟨359, true, (206193/1000000)⟩, ⟨259, true, (112367/500000)⟩, ⟨139, true, (435821/1000000)⟩, ⟨457, true, (4953/50000)⟩, ⟨36, true, (48077/500000)⟩, ⟨15, true, (133697/1000000)⟩, ⟨14, true, (144347/500000)⟩, ⟨59, true, (2142/15625)⟩, ⟨347, true, (98121/500000)⟩, ⟨389, true, (224783/1000000)⟩, ⟨358, true, (202507/1000000)⟩, ⟨138, true, (38371/200000)⟩, ⟨239, true, (9591/25000)⟩, ⟨234, true, (21633/125000)⟩, ⟨235, true, (85779/250000)⟩, ⟨38, true, (134843/1000000)⟩, ⟨469, true, (464079/1000000)⟩, ⟨149, true, (406431/1000000)⟩, ⟨145, true, (49893/125000)⟩, ⟨349, true, (125459/250000)⟩, ⟨345, true, (96169/250000)⟩, ⟨128, true, (198327/500000)⟩, ⟨249, true, (33477/50000)⟩, ⟨123, true, (315447/1000000)⟩, ⟨13, true, (27937/100000)⟩, ⟨35, true, (623437/1000000)⟩, ⟨34, true, (476373/1000000)⟩, ⟨137, false, (238103/500000)⟩, ⟨279, false, (409717/1000000)⟩, ⟨67, true, (56949/500000)⟩, ⟨279, true, (331763/1000000)⟩, ⟨267, true, (159327/1000000)⟩, ⟨17, true, (189593/1000000)⟩, ⟨368, true, (64039/500000)⟩, ⟨236, true, (129447/1000000)⟩, ⟨689, false, (571473/1000000)⟩, ⟨356, true, (67149/200000)⟩, ⟨135, false, (308243/500000)⟩, ⟨134, false, (30099/50000)⟩, ⟨139, false, (556887/1000000)⟩, ⟨179, true, (220431/1000000)⟩, ⟨248, true, (105607/500000)⟩, ⟨129, true, (374963/1000000)⟩, ⟨124, true, (604637/1000000)⟩, ⟨18, true, (330229/1000000)⟩, ⟨489, true, (52913/250000)⟩, ⟨48, true, (63529/125000)⟩, ⟨157, true, (210703/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨145, false, (243806795931/500000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1616379627/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 37, 38, 39, 40, 41, 45, 46, 48, 49, 50, 51, 52, 53, 56, 58, 59, 61, 63, 65, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [19, 6, 4, 78, 21, 77, 40], ⟨69, true, (209777/1000000)⟩⟩, ⟨.polynomial 105, [23, 47, 21, 18, 71, 49, 58], ⟨134, true, (509513/1000000)⟩⟩, ⟨.polynomial 93, [42, 58, 21, 19, 6, 50, 23], ⟨18, false, (4941/10000)⟩⟩, ⟨.polynomial 72, [1, 75, 22, 39, 24, 76, 44], ⟨246, true, (32921/125000)⟩⟩, ⟨.polynomial 22, [53, 76, 67, 77, 68, 37, 54], ⟨256, true, (3681/25000)⟩⟩, ⟨.polynomial 94, [27, 28, 25, 79, 75, 48, 45], ⟨258, true, (99323/200000)⟩⟩, ⟨.polynomial 61, [25, 80, 10, 49, 27, 29, 46], ⟨289, true, (546371/1000000)⟩⟩, ⟨.polynomial 23, [35, 79, 85, 21, 13, 31, 67], ⟨346, true, (152369/500000)⟩⟩]
def state50 : List Endpoint := [⟨346, true, (152369/500000)⟩, ⟨289, true, (546371/1000000)⟩, ⟨258, true, (99323/200000)⟩, ⟨256, true, (3681/25000)⟩, ⟨246, true, (32921/125000)⟩, ⟨18, false, (4941/10000)⟩, ⟨134, true, (509513/1000000)⟩, ⟨69, true, (209777/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 73, [16, 80, 85, 32, 86, 52, 68], ⟨146, true, (65433/250000)⟩⟩, ⟨.polynomial 24, [87, 2, 84, 33, 57, 81, 69], ⟨468, true, (169241/500000)⟩⟩, ⟨.polynomial 74, [17, 82, 87, 13, 10, 54, 70], ⟨156, true, (2889/12500)⟩⟩, ⟨.polynomial 106, [88, 43, 42, 55, 45, 83, 71], ⟨167, true, (96253/500000)⟩⟩, ⟨.polynomial 107, [34, 56, 32, 26, 10, 15, 67], ⟨135, true, (521669/1000000)⟩⟩, ⟨.polynomial 75, [68, 52, 58, 15, 57, 35, 32], ⟨235, false, (535937/1000000)⟩⟩, ⟨.polynomial 100, [51, 54, 4, 18, 61, 82, 32], ⟨138, false, (381001/1000000)⟩⟩, ⟨.polynomial 26, [84, 34, 78, 13, 17, 81, 67], ⟨379, true, (214019/1000000)⟩⟩]
def state51 : List Endpoint := [⟨379, true, (214019/1000000)⟩, ⟨138, false, (381001/1000000)⟩, ⟨235, false, (535937/1000000)⟩, ⟨135, true, (521669/1000000)⟩, ⟨167, true, (96253/500000)⟩, ⟨156, true, (2889/12500)⟩, ⟨468, true, (169241/500000)⟩, ⟨146, true, (65433/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 76, [43, 82, 23, 26, 42, 21, 55], ⟨47, true, (90749/500000)⟩⟩, ⟨.polynomial 108, [42, 82, 61, 27, 31, 83, 58], ⟨247, true, (3111/12500)⟩⟩, ⟨.polynomial 109, [73, 57, 33, 82, 32, 38, 39], ⟨125, false, (632697/1000000)⟩⟩, ⟨.polynomial 110, [47, 68, 27, 88, 45, 24, 59], ⟨57, true, (257311/1000000)⟩⟩, ⟨.polynomial 28, [35, 69, 65, 89, 45, 25, 60], ⟨257, true, (102947/500000)⟩⟩, ⟨.polynomial 78, [66, 84, 40, 0, 65, 26, 76], ⟨157, true, (3504/15625)⟩⟩, ⟨.polynomial 95, [34, 95, 16, 90, 96, 11, 8], ⟨168, true, (80711/500000)⟩⟩, ⟨.polynomial 79, [45, 0, 43, 58, 10, 13, 63], ⟨568, true, (240699/500000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (240699/500000)⟩, ⟨168, true, (80711/500000)⟩, ⟨157, true, (3504/15625)⟩, ⟨257, true, (102947/500000)⟩, ⟨57, true, (257311/1000000)⟩, ⟨125, false, (632697/1000000)⟩, ⟨247, true, (3111/12500)⟩, ⟨47, true, (90749/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [52, 66, 32, 8, 50, 89, 64], ⟨79, true, (160117/500000)⟩⟩, ⟨.polynomial 82, [31, 25, 63], ⟨35, true, (634991/1000000)⟩⟩, ⟨.polynomial 111, [32, 103, 94], ⟨13, true, (141077/500000)⟩⟩, ⟨.polynomial 112, [10, 7, 32], ⟨45, true, (537869/1000000)⟩⟩, ⟨.polynomial 31, [106, 103, 18], ⟨48, true, (262241/500000)⟩⟩, ⟨.polynomial 84, [12, 4, 94], ⟨49, true, (148683/250000)⟩⟩, ⟨.polynomial 96, [1, 0, 86], ⟨489, true, (124161/500000)⟩⟩, ⟨.polynomial 85, [31, 106, 7], ⟨58, true, (77749/100000)⟩⟩]
def state53 : List Endpoint := [⟨58, true, (77749/100000)⟩, ⟨489, true, (124161/500000)⟩, ⟨49, true, (148683/250000)⟩, ⟨48, true, (262241/500000)⟩, ⟨45, true, (537869/1000000)⟩, ⟨13, true, (141077/500000)⟩, ⟨35, true, (634991/1000000)⟩, ⟨79, true, (160117/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨58, true, (77749/100000)⟩, ⟨489, true, (124161/500000)⟩, ⟨48, true, (262241/500000)⟩, ⟨45, true, (537869/1000000)⟩, ⟨13, true, (141077/500000)⟩, ⟨35, true, (634991/1000000)⟩, ⟨568, true, (240699/500000)⟩, ⟨168, true, (80711/500000)⟩, ⟨157, true, (3504/15625)⟩, ⟨125, false, (632697/1000000)⟩, ⟨247, true, (3111/12500)⟩, ⟨379, true, (214019/1000000)⟩, ⟨138, false, (381001/1000000)⟩, ⟨235, false, (535937/1000000)⟩, ⟨135, true, (521669/1000000)⟩, ⟨167, true, (96253/500000)⟩, ⟨156, true, (2889/12500)⟩, ⟨146, true, (65433/250000)⟩, ⟨346, true, (152369/500000)⟩, ⟨256, true, (3681/25000)⟩, ⟨246, true, (32921/125000)⟩, ⟨18, false, (4941/10000)⟩, ⟨134, true, (509513/1000000)⟩, ⟨69, true, (209777/1000000)⟩, ⟨56, true, (50773/250000)⟩, ⟨169, true, (192573/1000000)⟩, ⟨359, true, (206193/1000000)⟩, ⟨259, true, (112367/500000)⟩, ⟨139, true, (435821/1000000)⟩, ⟨457, true, (4953/50000)⟩, ⟨15, true, (133697/1000000)⟩, ⟨14, true, (144347/500000)⟩, ⟨59, true, (2142/15625)⟩, ⟨347, true, (98121/500000)⟩, ⟨389, true, (224783/1000000)⟩, ⟨358, true, (202507/1000000)⟩, ⟨138, true, (38371/200000)⟩, ⟨239, true, (9591/25000)⟩, ⟨234, true, (21633/125000)⟩, ⟨235, true, (85779/250000)⟩, ⟨38, true, (134843/1000000)⟩, ⟨123, true, (315447/1000000)⟩, ⟨137, false, (238103/500000)⟩, ⟨279, false, (409717/1000000)⟩, ⟨279, true, (331763/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨129, false, (4056806647/7812500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨25, false, (143612394449/250000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 8, 9, 10, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 57, 61, 62, 64, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 85, [24, 51, 68], ⟨568, false, (1437/2500)⟩⟩, ⟨.polynomial 101, [71, 69, 8], ⟨18, true, (173711/500000)⟩⟩, ⟨.polynomial 86, [22, 68, 19], ⟨124, true, (6181/10000)⟩⟩, ⟨.polynomial 33, [13, 47, 62], ⟨249, true, (673643/1000000)⟩⟩, ⟨.polynomial 64, [23, 70, 20], ⟨125, true, (1473/3125)⟩⟩, ⟨.polynomial 35, [71, 70, 30], ⟨129, true, (378573/1000000)⟩⟩, ⟨.polynomial 36, [39, 69, 35], ⟨345, true, (194151/500000)⟩⟩, ⟨.polynomial 37, [40, 18, 66], ⟨349, true, (503261/1000000)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (503261/1000000)⟩, ⟨345, true, (194151/500000)⟩, ⟨129, true, (378573/1000000)⟩, ⟨125, true, (1473/3125)⟩, ⟨249, true, (673643/1000000)⟩, ⟨124, true, (6181/10000)⟩, ⟨18, true, (173711/500000)⟩, ⟨568, false, (1437/2500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 39, [37, 68, 16], ⟨145, true, (104079/250000)⟩⟩, ⟨.polynomial 41, [11, 65], ⟨248, true, (217967/1000000)⟩⟩, ⟨.polynomial 65, [38, 52], ⟨179, true, (116473/500000)⟩⟩, ⟨.polynomial 65, [56, 53], ⟨139, false, (136791/250000)⟩⟩, ⟨.polynomial 42, [3], ⟨134, false, (145921/250000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (305849/500000)⟩⟩, ⟨.polynomial 43, [28], ⟨345, false, (478331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 34, 39, 87, 84, 9, 73], ⟨169, true, (96981/500000)⟩⟩]
def state55 : List Endpoint := [⟨169, true, (96981/500000)⟩, ⟨345, false, (478331/1000000)⟩, ⟨135, false, (305849/500000)⟩, ⟨134, false, (145921/250000)⟩, ⟨139, false, (136791/250000)⟩, ⟨179, true, (116473/500000)⟩, ⟨248, true, (217967/1000000)⟩, ⟨145, true, (104079/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 81, 39, 88, 21, 55, 42], ⟨356, true, (10969/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 23, 85, 41, 22, 57], ⟨36, true, (49627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [69, 24, 86, 42, 48, 16], ⟨16, true, (19059/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 26, 87, 0, 92, 60, 86], ⟨236, true, (134869/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 7,9, true⟩, [29, 36, 86, 39, 63, 77, 65], ⟨679, false, (61707/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [69, 5, 86, 87, 88, 57, 55], ⟨368, true, (67153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [7, 51, 85, 55, 26, 53, 52], ⟨17, true, (194577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 52, 86, 56, 3, 43, 42], ⟨267, true, (164927/1000000)⟩⟩]
def state56 : List Endpoint := [⟨267, true, (164927/1000000)⟩, ⟨17, true, (194577/1000000)⟩, ⟨368, true, (67153/500000)⟩, ⟨679, false, (61707/200000)⟩, ⟨236, true, (134869/1000000)⟩, ⟨16, true, (19059/200000)⟩, ⟨36, true, (49627/500000)⟩, ⟨356, true, (10969/31250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 53, 87, 57, 61, 20, 51], ⟨279, true, (172461/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 14, 84, 85, 96, 6, 48], ⟨67, true, (7259/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [72, 15, 85, 86, 64, 67, 63], ⟨237, true, (24167/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 16, 86, 87, 24, 23], ⟨247, true, (251081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [74, 17, 87, 88, 77, 22], ⟨279, false, (81803/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [75, 18, 88, 89, 51, 21], ⟨347, true, (24607/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [76, 19, 89, 90, 17, 18], ⟨137, false, (463133/1000000)⟩⟩, ⟨.polynomial 0, [13, 102, 49], ⟨34, true, (15531/31250)⟩⟩]
def state57 : List Endpoint := [⟨34, true, (15531/31250)⟩, ⟨137, false, (463133/1000000)⟩, ⟨347, true, (24607/125000)⟩, ⟨279, false, (81803/200000)⟩, ⟨247, true, (251081/1000000)⟩, ⟨237, true, (24167/100000)⟩, ⟨67, true, (7259/62500)⟩, ⟨279, true, (172461/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨34, true, (15531/31250)⟩, ⟨137, false, (463133/1000000)⟩, ⟨347, true, (24607/125000)⟩, ⟨279, false, (81803/200000)⟩, ⟨247, true, (251081/1000000)⟩, ⟨237, true, (24167/100000)⟩, ⟨67, true, (7259/62500)⟩, ⟨279, true, (172461/500000)⟩, ⟨267, true, (164927/1000000)⟩, ⟨17, true, (194577/1000000)⟩, ⟨368, true, (67153/500000)⟩, ⟨679, false, (61707/200000)⟩, ⟨236, true, (134869/1000000)⟩, ⟨16, true, (19059/200000)⟩, ⟨36, true, (49627/500000)⟩, ⟨356, true, (10969/31250)⟩, ⟨169, true, (96981/500000)⟩, ⟨135, false, (305849/500000)⟩, ⟨134, false, (145921/250000)⟩, ⟨179, true, (116473/500000)⟩, ⟨248, true, (217967/1000000)⟩, ⟨145, true, (104079/250000)⟩, ⟨125, true, (1473/3125)⟩, ⟨124, true, (6181/10000)⟩, ⟨568, false, (1437/2500)⟩, ⟨58, true, (77749/100000)⟩, ⟨489, true, (124161/500000)⟩, ⟨48, true, (262241/500000)⟩, ⟨45, true, (537869/1000000)⟩, ⟨168, true, (80711/500000)⟩, ⟨157, true, (3504/15625)⟩, ⟨379, true, (214019/1000000)⟩, ⟨138, false, (381001/1000000)⟩, ⟨235, false, (535937/1000000)⟩, ⟨135, true, (521669/1000000)⟩, ⟨167, true, (96253/500000)⟩, ⟨134, true, (509513/1000000)⟩, ⟨56, true, (50773/250000)⟩, ⟨359, true, (206193/1000000)⟩, ⟨139, true, (435821/1000000)⟩, ⟨457, true, (4953/50000)⟩, ⟨15, true, (133697/1000000)⟩, ⟨59, true, (2142/15625)⟩, ⟨358, true, (202507/1000000)⟩, ⟨239, true, (9591/25000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨289, false, (21079622937/25000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨48, false, (62309/100000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 27, 29, 31, 32, 33, 34, 35, 39, 40, 43, 44, 45, 46, 47, 54, 56, 58, 60, 61, 62, 64, 67, 69, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 66, [14, 37, 15], ⟨35, true, (326677/500000)⟩⟩, ⟨.polynomial 102, [15, 14, 61], ⟨13, true, (287549/1000000)⟩⟩, ⟨.polynomial 113, [15, 68, 31], ⟨18, true, (349717/1000000)⟩⟩, ⟨.polynomial 44, [15, 67, 63], ⟨123, true, (320869/1000000)⟩⟩, ⟨.polynomial 45, [8, 11, 61], ⟨249, true, (689003/1000000)⟩⟩, ⟨.polynomial 114, [69, 13, 40], ⟨127, true, (450433/1000000)⟩⟩, ⟨.polynomial 48, [70, 69, 22], ⟨129, true, (189981/500000)⟩⟩, ⟨.polynomial 49, [9, 68, 47], ⟨345, true, (97229/250000)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (97229/250000)⟩, ⟨129, true, (189981/500000)⟩, ⟨127, true, (450433/1000000)⟩, ⟨249, true, (689003/1000000)⟩, ⟨123, true, (320869/1000000)⟩, ⟨18, true, (349717/1000000)⟩, ⟨13, true, (287549/1000000)⟩, ⟨35, true, (326677/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 50, [10, 39, 65], ⟨349, true, (4031/8000)⟩⟩, ⟨.polynomial 3, [67, 66, 28], ⟨149, true, (209473/500000)⟩⟩, ⟨.polynomial 115, [38, 7, 37, 51, 60], ⟨14, true, (37063/125000)⟩⟩, ⟨.polynomial 116, [0, 77, 79, 8, 63], ⟨16, true, (24113/250000)⟩⟩, ⟨.polynomial 117, [37, 79, 54, 9, 61], ⟨15, true, (5523/40000)⟩⟩, ⟨.polynomial 118, [78, 8, 57, 33, 60], ⟨234, true, (87583/500000)⟩⟩, ⟨.polynomial 90, [83, 57, 13, 79, 47], ⟨38, true, (29703/200000)⟩⟩, ⟨.polynomial 51, [1, 49, 11, 7, 33], ⟨235, true, (185177/500000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (185177/500000)⟩, ⟨38, true, (29703/200000)⟩, ⟨234, true, (87583/500000)⟩, ⟨15, true, (5523/40000)⟩, ⟨16, true, (24113/250000)⟩, ⟨14, true, (37063/125000)⟩, ⟨149, true, (209473/500000)⟩, ⟨349, true, (4031/8000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 51, [49, 34, 12, 8, 50], ⟨234, false, (180217/500000)⟩⟩, ⟨.polynomial 8, [13, 79, 82, 53, 49], ⟨234, true, (202691/1000000)⟩⟩, ⟨.polynomial 8, [14, 80, 83, 54, 1], ⟨138, true, (214257/1000000)⟩⟩, ⟨.polynomial 52, [1, 58, 15, 10, 37], ⟨239, true, (428339/1000000)⟩⟩, ⟨.polynomial 119, [20, 41, 9, 12, 38], ⟨45, true, (276023/500000)⟩⟩, ⟨.polynomial 120, [21, 11, 10, 12, 39], ⟨49, true, (612683/1000000)⟩⟩, ⟨.polynomial 121, [4, 43, 45, 14, 40], ⟨245, true, (278209/500000)⟩⟩, ⟨.polynomial 122, [71, 41, 46, 14, 13], ⟨234, false, (356583/1000000)⟩⟩]
def state60 : List Endpoint := [⟨234, false, (356583/1000000)⟩, ⟨245, true, (278209/500000)⟩, ⟨49, true, (612683/1000000)⟩, ⟨45, true, (276023/500000)⟩, ⟨239, true, (428339/1000000)⟩, ⟨138, true, (214257/1000000)⟩, ⟨234, true, (202691/1000000)⟩, ⟨234, false, (180217/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 10, [47, 81, 19, 82, 70], ⟨247, true, (127033/500000)⟩⟩, ⟨.polynomial 11, [61, 82, 16, 83, 71], ⟨347, true, (12311/62500)⟩⟩, ⟨.polynomial 70, [25, 82, 13, 64, 43], ⟨59, true, (1167/8000)⟩⟩, ⟨.polynomial 53, [25, 48, 14, 63, 44], ⟨14, true, (38839/125000)⟩⟩, ⟨.polynomial 54, [0, 84, 95, 49, 74], ⟨15, true, (28263/200000)⟩⟩, ⟨.polynomial 103, [66, 39, 95, 44, 53], ⟨36, true, (20849/200000)⟩⟩, ⟨.polynomial 123, [35, 60, 24, 91, 31], ⟨257, true, (20747/100000)⟩⟩, ⟨.polynomial 18, [6, 86, 0, 88, 34], ⟨457, true, (104941/1000000)⟩⟩]
def state61 : List Endpoint := [⟨457, true, (104941/1000000)⟩, ⟨257, true, (20747/100000)⟩, ⟨36, true, (20849/200000)⟩, ⟨15, true, (28263/200000)⟩, ⟨14, true, (38839/125000)⟩, ⟨59, true, (1167/8000)⟩, ⟨347, true, (12311/62500)⟩, ⟨247, true, (127033/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨457, true, (104941/1000000)⟩, ⟨257, true, (20747/100000)⟩, ⟨36, true, (20849/200000)⟩, ⟨15, true, (28263/200000)⟩, ⟨14, true, (38839/125000)⟩, ⟨59, true, (1167/8000)⟩, ⟨347, true, (12311/62500)⟩, ⟨234, false, (356583/1000000)⟩, ⟨245, true, (278209/500000)⟩, ⟨49, true, (612683/1000000)⟩, ⟨45, true, (276023/500000)⟩, ⟨239, true, (428339/1000000)⟩, ⟨138, true, (214257/1000000)⟩, ⟨234, true, (202691/1000000)⟩, ⟨235, true, (185177/500000)⟩, ⟨38, true, (29703/200000)⟩, ⟨16, true, (24113/250000)⟩, ⟨149, true, (209473/500000)⟩, ⟨349, true, (4031/8000)⟩, ⟨345, true, (97229/250000)⟩, ⟨129, true, (189981/500000)⟩, ⟨127, true, (450433/1000000)⟩, ⟨123, true, (320869/1000000)⟩, ⟨18, true, (349717/1000000)⟩, ⟨35, true, (326677/500000)⟩, ⟨279, false, (81803/200000)⟩, ⟨67, true, (7259/62500)⟩, ⟨279, true, (172461/500000)⟩, ⟨17, true, (194577/1000000)⟩, ⟨368, true, (67153/500000)⟩, ⟨679, false, (61707/200000)⟩, ⟨134, false, (145921/250000)⟩, ⟨179, true, (116473/500000)⟩, ⟨145, true, (104079/250000)⟩, ⟨125, true, (1473/3125)⟩, ⟨489, true, (124161/500000)⟩, ⟨48, true, (262241/500000)⟩, ⟨379, true, (214019/1000000)⟩, ⟨179, false, (292459/1000000)⟩, ⟨149, false, (478458937749/1000000000000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨58, false, (217723/250000)⟩, ⟨49, false, (153161033897/200000000000)⟩, ⟨29, false, (473717846003/1000000000000)⟩, ⟨24, false, (298927857853/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26, 28, 29, 31, 35, 38, 39, 41, 42, 43, 50, 51, 53, 54, 58, 59, 63, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 71, [11, 17, 20, 18, 40], ⟨139, true, (23489/50000)⟩⟩, ⟨.polynomial 19, [21, 47, 28, 48, 39], ⟨259, true, (57627/250000)⟩⟩, ⟨.polynomial 104, [1, 48, 39, 49, 40], ⟨359, true, (217443/1000000)⟩⟩, ⟨.polynomial 20, [58, 12, 57, 7, 23, 62, 48], ⟨169, true, (25343/125000)⟩⟩, ⟨.polynomial 124, [35, 46, 16, 14, 57, 7, 28], ⟨148, false, (144219/250000)⟩⟩, ⟨.polynomial 57, [22, 7, 4, 64, 23, 21, 36], ⟨69, true, (116469/500000)⟩⟩, ⟨.polynomial 105, [37, 48, 25, 29, 39, 21, 42], ⟨135, false, (591987/1000000)⟩⟩, ⟨.polynomial 93, [24, 22, 6, 43, 25, 30, 48], ⟨134, true, (278349/500000)⟩⟩]
def state62 : List Endpoint := [⟨134, true, (278349/500000)⟩, ⟨135, false, (591987/1000000)⟩, ⟨69, true, (116469/500000)⟩, ⟨148, false, (144219/250000)⟩, ⟨169, true, (25343/125000)⟩, ⟨359, true, (217443/1000000)⟩, ⟨259, true, (57627/250000)⟩, ⟨139, true, (23489/50000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 93, [25, 23, 7, 44, 26, 31, 39], ⟨89, true, (207657/250000)⟩⟩, ⟨.polynomial 93, [40, 50, 26, 24, 27, 32, 45], ⟨139, false, (514589/1000000)⟩⟩, ⟨.polynomial 93, [41, 51, 27, 25, 9, 46, 33], ⟨349, false, (142769/250000)⟩⟩, ⟨.polynomial 93, [42, 52, 28, 26, 10, 47, 29], ⟨18, false, (198179/500000)⟩⟩, ⟨.polynomial 125, [63, 3, 8, 27, 11, 69, 0], ⟨369, true, (381091/1000000)⟩⟩, ⟨.polynomial 126, [6, 56, 32, 71, 5, 18, 46], ⟨39, false, (403503/500000)⟩⟩, ⟨.polynomial 127, [65, 5, 43, 72, 26, 8, 0], ⟨168, true, (173043/1000000)⟩⟩, ⟨.polynomial 128, [19, 71, 51, 37, 3, 22, 10], ⟨23, true, (96817/1000000)⟩⟩]
def state63 : List Endpoint := [⟨23, true, (96817/1000000)⟩, ⟨168, true, (173043/1000000)⟩, ⟨39, false, (403503/500000)⟩, ⟨369, true, (381091/1000000)⟩, ⟨18, false, (198179/500000)⟩, ⟨349, false, (142769/250000)⟩, ⟨139, false, (514589/1000000)⟩, ⟨89, true, (207657/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 129, [32, 72, 1, 0, 73, 38, 4], ⟨236, true, (140187/1000000)⟩⟩, ⟨.polynomial 130, [66, 28, 49, 30, 65, 39, 56], ⟨237, true, (24431/100000)⟩⟩, ⟨.polynomial 131, [65, 0, 17, 19, 15, 39, 11], ⟨279, true, (36847/100000)⟩⟩, ⟨.polynomial 106, [35, 0, 45, 39, 47, 73, 63], ⟨167, true, (206379/1000000)⟩⟩, ⟨.polynomial 107, [13, 60, 53, 31, 12, 18, 40], ⟨345, false, (52881/125000)⟩⟩, ⟨.polynomial 107, [14, 61, 40, 41, 13, 19, 32], ⟨145, false, (446593/1000000)⟩⟩, ⟨.polynomial 107, [41, 42, 55, 33, 14, 20, 62], ⟨135, true, (575561/1000000)⟩⟩, ⟨.polynomial 107, [42, 43, 56, 34, 15, 21, 16], ⟨249, true, (767619/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (767619/1000000)⟩, ⟨135, true, (575561/1000000)⟩, ⟨145, false, (446593/1000000)⟩, ⟨345, false, (52881/125000)⟩, ⟨167, true, (206379/1000000)⟩, ⟨279, true, (36847/100000)⟩, ⟨237, true, (24431/100000)⟩, ⟨236, true, (140187/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (767619/1000000)⟩, ⟨135, true, (575561/1000000)⟩, ⟨145, false, (446593/1000000)⟩, ⟨345, false, (52881/125000)⟩, ⟨167, true, (206379/1000000)⟩, ⟨237, true, (24431/100000)⟩, ⟨236, true, (140187/1000000)⟩, ⟨369, true, (381091/1000000)⟩, ⟨349, false, (142769/250000)⟩, ⟨139, false, (514589/1000000)⟩, ⟨134, true, (278349/500000)⟩, ⟨135, false, (591987/1000000)⟩, ⟨169, true, (25343/125000)⟩, ⟨359, true, (217443/1000000)⟩, ⟨259, true, (57627/250000)⟩, ⟨457, true, (104941/1000000)⟩, ⟨36, true, (20849/200000)⟩, ⟨14, true, (38839/125000)⟩, ⟨347, true, (12311/62500)⟩, ⟨245, true, (278209/500000)⟩, ⟨239, true, (428339/1000000)⟩, ⟨234, true, (202691/1000000)⟩, ⟨235, true, (185177/500000)⟩, ⟨149, true, (209473/500000)⟩, ⟨129, true, (189981/500000)⟩, ⟨123, true, (320869/1000000)⟩, ⟨35, true, (326677/500000)⟩, ⟨279, false, (81803/200000)⟩, ⟨368, true, (67153/500000)⟩, ⟨679, false, (61707/200000)⟩, ⟨134, false, (145921/250000)⟩, ⟨145, true, (104079/250000)⟩, ⟨125, true, (1473/3125)⟩, ⟨489, true, (124161/500000)⟩, ⟨48, true, (262241/500000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨89, false, (217723/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 6, 7, 11, 13, 14, 16, 17, 20, 21, 22, 24, 26, 28, 30, 32, 35, 37, 38, 41, 44, 46, 48, 49, 53, 54, 55, 57, 58, 59, 60, 64, 65, 70, 71, 72, 73, 74, 75, 76, 82] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 132, [15, 20, 43, 0, 18, 14, 27], ⟨345, true, (197723/500000)⟩⟩, ⟨.polynomial 132, [16, 21, 44, 1, 19, 15, 4], ⟨279, true, (47791/125000)⟩⟩, ⟨.polynomial 133, [12, 0, 42, 22, 20, 26, 37], ⟨137, true, (41483/100000)⟩⟩, ⟨.polynomial 134, [20, 16, 26, 29, 47, 2, 14], ⟨49, true, (319313/500000)⟩⟩, ⟨.polynomial 135, [31, 7, 43, 26, 4, 47, 17], ⟨247, false, (154527/500000)⟩⟩, ⟨.polynomial 25, [45, 18, 44, 6, 28, 48, 8], ⟨179, true, (133213/500000)⟩⟩, ⟨.polynomial 136, [35, 17, 10, 19, 18, 49, 0], ⟨356, false, (89269/200000)⟩⟩, ⟨.polynomial 137, [41, 14, 40, 23, 3, 35, 43], ⟨346, true, (357717/1000000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (357717/1000000)⟩, ⟨356, false, (89269/200000)⟩, ⟨179, true, (133213/500000)⟩, ⟨247, false, (154527/500000)⟩, ⟨49, true, (319313/500000)⟩, ⟨137, true, (41483/100000)⟩, ⟨279, true, (47791/125000)⟩, ⟨345, true, (197723/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 138, [27, 50, 39, 14, 40, 0, 1], ⟨124, true, (124891/200000)⟩⟩, ⟨.polynomial 26, [52, 32, 46, 19, 22, 49, 11], ⟨379, true, (62113/250000)⟩⟩, ⟨.polynomial 108, [19, 5, 35, 49, 30, 50, 34], ⟨347, false, (11759/50000)⟩⟩, ⟨.polynomial 27, [12, 50, 8, 52, 54, 34, 19], ⟨157, true, (229511/1000000)⟩⟩, ⟨.polynomial 139, [39, 23, 2, 44, 32, 0, 17], ⟨159, false, (5467/50000)⟩⟩, ⟨.polynomial 139, [18, 51, 3, 45, 33, 1, 40], ⟨135, true, (582227/1000000)⟩⟩, ⟨.polynomial 139, [41, 25, 19, 52, 4, 46, 34], ⟨157, false, (238831/1000000)⟩⟩, ⟨.polynomial 140, [54, 1, 5, 46, 4, 2, 23], ⟨157, true, (230909/1000000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (230909/1000000)⟩, ⟨157, false, (238831/1000000)⟩, ⟨135, true, (582227/1000000)⟩, ⟨159, false, (5467/50000)⟩, ⟨157, true, (229511/1000000)⟩, ⟨347, false, (11759/50000)⟩, ⟨379, true, (62113/250000)⟩, ⟨124, true, (124891/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨157, true, (230909/1000000)⟩, ⟨157, false, (238831/1000000)⟩, ⟨124, true, (124891/200000)⟩, ⟨457, true, (104941/1000000)⟩, ⟨234, true, (202691/1000000)⟩, ⟨149, true, (209473/500000)⟩, ⟨129, true, (189981/500000)⟩, ⟨123, true, (320869/1000000)⟩, ⟨134, false, (145921/250000)⟩, ⟨249, false, (78952677183/100000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 7, 31, 37, 39, 40, 41, 46, 51, 53, 59] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 28, [4, 0, 2, 11, 7, 3, 8], ⟨257, true, (237371/1000000)⟩⟩, ⟨.polynomial 78, [10, 2, 6, 0, 7, 4, 11], ⟨124, false, (529509/1000000)⟩⟩]
def state67 : List Endpoint := [⟨124, false, (529509/1000000)⟩, ⟨257, true, (237371/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  exact false_of_endpoints (index := areaIndex (2,4,1))
    (l := 4) (u := 0) (low := (124891/200000)) (high := (529509/1000000))
    hstate67 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmmmm
