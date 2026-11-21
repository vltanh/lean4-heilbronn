module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsR

/-! The scalar contradiction of the HA/RE route Rppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppmpm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,0,7) true, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,3) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) false, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((253826001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (3,5,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((39280574551353/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (4,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10658156073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 2, false, true⟩]) ht3 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (5,0,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,0,7) true) := by
    apply Bracket.fact_intro (9,0,7) true
    change 0 < sarea (W 9) (W 0) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,0,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,0,7) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,0,7) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
          [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,0,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (84237837781/173252750000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (84237837781/173252750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((84237837781/173252750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(-1,[125, 69]), (-1,[159, 26]), (1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [[(-1,[45, 149]), (-1,[14, 459]), (1,[49, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 9 0 4 5 1
def clause : Clause := [[(-1,[45, 169]), (-1,[145, 69]), (1,[15, 469]), (-1,[14, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (-1,[125, 69]), (1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (-1,[56]), (1,[26]), (1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,9) 6
def clause : Clause := [[(1,[19]), (-1,[16]), (-1,[169]), (-1,[69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (-1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 34, 31], ⟨157, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [58, 44, 57, 47, 10], ⟨29, true, (131047/1000000)⟩⟩, ⟨.polynomial 2, [42, 38, 41, 39, 4], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [41, 34, 40, 37, 7], ⟨247, true, (26061/200000)⟩⟩, ⟨.polynomial 4, [60, 22, 47, 39, 13], ⟨129, true, (153241/500000)⟩⟩, ⟨.polynomial 5, [55, 29, 50, 34, 18], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 6, [56, 24, 49, 29, 15], ⟨149, true, (75001/500000)⟩⟩, ⟨.polynomial 7, [42, 31, 39, 32, 14], ⟨156, true, (159429/1000000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (159429/1000000)⟩, ⟨149, true, (75001/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨129, true, (153241/500000)⟩, ⟨247, true, (26061/200000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨29, true, (131047/1000000)⟩, ⟨157, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 39, 52, 42, 7], ⟨27, true, (111043/1000000)⟩⟩, ⟨.polynomial 9, [7, 27, 52, 42, 10], ⟨59, true, (39103/250000)⟩⟩, ⟨.polynomial 10, [50, 59, 34, 68, 42, 63, 22], ⟨236, true, (158159/1000000)⟩⟩, ⟨.polynomial 11, [46, 52, 29, 66, 44, 56, 12], ⟨56, true, (172239/1000000)⟩⟩, ⟨.polynomial 12, [30, 3, 7, 59, 45, 56, 16], ⟨79, true, (34751/250000)⟩⟩, ⟨.polynomial 13, [45, 0, 29, 11, 44, 54, 21], ⟨267, true, (58907/500000)⟩⟩, ⟨.polynomial 14, [67, 46, 42, 70, 63, 54, 20], ⟨36, true, (37107/250000)⟩⟩, ⟨.polynomial 15, [6, 62, 49], ⟨25, true, (297043/1000000)⟩⟩]
def state1 : List Endpoint := [⟨25, true, (297043/1000000)⟩, ⟨36, true, (37107/250000)⟩, ⟨267, true, (58907/500000)⟩, ⟨79, true, (34751/250000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨236, true, (158159/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨27, true, (111043/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 24, 9], ⟨49, true, (82119/200000)⟩⟩, ⟨.polynomial 17, [5, 62, 9], ⟨15, true, (106167/250000)⟩⟩, ⟨.polynomial 18, [7, 50, 42], ⟨123, true, (344159/1000000)⟩⟩, ⟨.polynomial 19, [25, 51, 13], ⟨246, false, (312033/500000)⟩⟩, ⟨.polynomial 20, [16, 6, 40], ⟨246, true, (341119/1000000)⟩⟩, ⟨.polynomial 21, [53, 7, 37], ⟨127, true, (151907/500000)⟩⟩, ⟨.polynomial 22, [41, 2], ⟨248, true, (68/625)⟩⟩, ⟨.polynomial 23, [5], ⟨13, true, (106167/250000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (106167/250000)⟩, ⟨248, true, (68/625)⟩, ⟨127, true, (151907/500000)⟩, ⟨246, true, (341119/1000000)⟩, ⟨246, false, (312033/500000)⟩, ⟨123, true, (344159/1000000)⟩, ⟨15, true, (106167/250000)⟩, ⟨49, true, (82119/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 25, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [39, 50, 71, 11, 1, 0], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [40, 51, 72, 12, 10, 53, 20], ⟨469, true, (195799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [40, 22, 73, 77, 87, 25, 9], ⟨236, true, (187923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [41, 23, 74, 78, 19, 50, 47], ⟨569, true, (53213/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [41, 50, 72, 78, 13, 2], ⟨479, true, (115987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,1, false⟩, [42, 51, 73, 79, 13, 54, 23], ⟨157, true, (187981/1000000)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (187981/1000000)⟩, ⟨479, true, (115987/1000000)⟩, ⟨569, true, (53213/500000)⟩, ⟨236, true, (187923/1000000)⟩, ⟨469, true, (195799/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [43, 52, 74, 80, 22, 53, 2], ⟨579, true, (107697/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [41, 48, 74, 78, 24, 11, 63], ⟨267, true, (142107/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [42, 49, 75, 79, 81, 2, 1], ⟨567, true, (58267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,4, true⟩, [42, 59, 67, 6, 93, 88, 47], ⟨46, false, (478277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [43, 60, 68, 7, 33, 42], ⟨246, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [43, 31, 69, 16, 75, 41], ⟨256, false, (580557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [44, 32, 70, 17, 41, 60, 38], ⟨568, false, (735347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 33, 71, 18, 72, 60, 57], ⟨569, true, (7927/62500)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (7927/62500)⟩, ⟨568, false, (735347/1000000)⟩, ⟨256, false, (580557/1000000)⟩, ⟨246, false, (76781/125000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨567, true, (58267/500000)⟩, ⟨267, true, (142107/1000000)⟩, ⟨579, true, (107697/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (7927/62500)⟩, ⟨568, false, (735347/1000000)⟩, ⟨256, false, (580557/1000000)⟩, ⟨246, false, (76781/125000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨567, true, (58267/500000)⟩, ⟨267, true, (142107/1000000)⟩, ⟨479, true, (115987/1000000)⟩, ⟨236, true, (187923/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨13, true, (106167/250000)⟩, ⟨248, true, (68/625)⟩, ⟨127, true, (151907/500000)⟩, ⟨25, true, (297043/1000000)⟩, ⟨56, true, (172239/1000000)⟩, ⟨156, true, (159429/1000000)⟩, ⟨149, true, (75001/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨247, true, (26061/200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 16, 17, 18, 24, 28, 32, 33, 34, 36, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 70, 72, 73, 74, 75, 77, 78, 79, 81, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [3, 37, 6, 19, 48, 40, 16], ⟨157, true, (108751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [4, 38, 7, 20, 47, 39, 1], ⟨579, true, (64169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [25, 9, 46, 21, 65, 59, 54], ⟨67, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [25, 2, 16, 50, 13, 30], ⟨17, false, (240179/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [26, 3, 17, 51, 26], ⟨127, false, (132207/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [27, 4, 18, 52, 27], ⟨157, false, (110629/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [8, 11, 12, 53, 18, 45, 42], ⟨478, true, (125967/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [8, 38, 41, 12, 21, 70, 69], ⟨27, true, (23761/200000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (23761/200000)⟩, ⟨478, true, (125967/1000000)⟩, ⟨157, false, (110629/250000)⟩, ⟨127, false, (132207/250000)⟩, ⟨17, false, (240179/500000)⟩, ⟨67, true, (22547/200000)⟩, ⟨579, true, (64169/500000)⟩, ⟨157, true, (108751/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [66, 34], ⟨49, true, (460923/1000000)⟩⟩, ⟨.polynomial 27, [14, 42], ⟨125, true, (22387/31250)⟩⟩, ⟨.polynomial 28, [2, 65, 57], ⟨25, true, (60961/200000)⟩⟩, ⟨.polynomial 29, [67, 8, 48], ⟨46, true, (59747/200000)⟩⟩, ⟨.polynomial 30, [66, 9, 45], ⟨17, true, (59747/200000)⟩⟩, ⟨.polynomial 31, [21, 58, 54], ⟨123, true, (373923/1000000)⟩⟩, ⟨.polynomial 32, [61, 58, 12], ⟨259, true, (157169/500000)⟩⟩, ⟨.polynomial 33, [60, 21, 48], ⟨127, true, (328107/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (328107/1000000)⟩, ⟨259, true, (157169/500000)⟩, ⟨123, true, (373923/1000000)⟩, ⟨17, true, (59747/200000)⟩, ⟨46, true, (59747/200000)⟩, ⟨25, true, (60961/200000)⟩, ⟨125, true, (22387/31250)⟩, ⟨49, true, (460923/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [53, 9, 47], ⟨468, true, (311967/1000000)⟩⟩, ⟨.polynomial 35, [78, 71, 28, 5, 46], ⟨36, true, (101709/500000)⟩⟩, ⟨.polynomial 2, [4, 30, 69, 67, 39], ⟨234, true, (125689/1000000)⟩⟩, ⟨.polynomial 3, [69, 3, 68, 66, 41], ⟨247, true, (27941/200000)⟩⟩, ⟨.polynomial 36, [79, 37, 78, 58, 48], ⟨145, true, (63379/500000)⟩⟩, ⟨.polynomial 37, [79, 58, 77, 39, 25], ⟨147, true, (165947/1000000)⟩⟩, ⟨.polynomial 6, [80, 57, 75, 1, 49], ⟨149, true, (151377/1000000)⟩⟩, ⟨.polynomial 38, [81, 56, 77, 1, 19], ⟨146, true, (16649/100000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (16649/100000)⟩, ⟨149, true, (151377/1000000)⟩, ⟨147, true, (165947/1000000)⟩, ⟨145, true, (63379/500000)⟩, ⟨247, true, (27941/200000)⟩, ⟨234, true, (125689/1000000)⟩, ⟨36, true, (101709/500000)⟩, ⟨468, true, (311967/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [14, 57, 69, 23, 19], ⟨156, true, (164233/1000000)⟩⟩, ⟨.polynomial 8, [80, 9, 12, 72, 19], ⟨27, true, (65869/500000)⟩⟩, ⟨.polynomial 40, [12, 41, 67, 15, 71, 86, 53], ⟨236, true, (51723/250000)⟩⟩, ⟨.polynomial 11, [17, 79, 62, 90, 12, 81, 47], ⟨56, true, (90783/500000)⟩⟩, ⟨.polynomial 41, [38, 86, 52], ⟨24, false, (86299/200000)⟩⟩, ⟨.polynomial 15, [3, 84, 76], ⟨25, true, (158869/500000)⟩⟩, ⟨.polynomial 18, [3, 75, 71], ⟨123, true, (98223/250000)⟩⟩, ⟨.polynomial 20, [11, 37, 68], ⟨246, true, (93703/250000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (93703/250000)⟩, ⟨123, true, (98223/250000)⟩, ⟨25, true, (158869/500000)⟩, ⟨24, false, (86299/200000)⟩, ⟨56, true, (90783/500000)⟩, ⟨236, true, (51723/250000)⟩, ⟨27, true, (65869/500000)⟩, ⟨156, true, (164233/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨246, true, (93703/250000)⟩, ⟨123, true, (98223/250000)⟩, ⟨25, true, (158869/500000)⟩, ⟨24, false, (86299/200000)⟩, ⟨56, true, (90783/500000)⟩, ⟨27, true, (65869/500000)⟩, ⟨156, true, (164233/1000000)⟩, ⟨146, true, (16649/100000)⟩, ⟨149, true, (151377/1000000)⟩, ⟨145, true, (63379/500000)⟩, ⟨247, true, (27941/200000)⟩, ⟨234, true, (125689/1000000)⟩, ⟨36, true, (101709/500000)⟩, ⟨468, true, (311967/1000000)⟩, ⟨127, true, (328107/1000000)⟩, ⟨259, true, (157169/500000)⟩, ⟨46, true, (59747/200000)⟩, ⟨125, true, (22387/31250)⟩, ⟨49, true, (460923/1000000)⟩, ⟨17, false, (240179/500000)⟩, ⟨67, true, (22547/200000)⟩, ⟨579, true, (64169/500000)⟩, ⟨157, true, (108751/500000)⟩, ⟨246, false, (76781/125000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 28, 29, 30, 31, 35, 36, 41, 42, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [29, 50, 14], ⟨157, false, (418223/1000000)⟩⟩, ⟨.polynomial 22, [14, 24], ⟨248, true, (2493/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [39, 47, 58, 14, 20, 48, 10], ⟨469, true, (101939/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [39, 10, 59, 19, 67, 14, 4], ⟨236, true, (108007/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [28, 46, 24, 62, 63, 11], ⟨147, true, (4183/25000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [29, 47, 25, 63, 23, 2], ⟨479, true, (129269/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [25, 46, 26, 62, 65, 1], ⟨146, true, (41689/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [40, 46, 61, 63, 12, 21, 55], ⟨267, true, (151761/1000000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (151761/1000000)⟩, ⟨146, true, (41689/250000)⟩, ⟨479, true, (129269/1000000)⟩, ⟨147, true, (4183/25000)⟩, ⟨236, true, (108007/500000)⟩, ⟨469, true, (101939/500000)⟩, ⟨248, true, (2493/20000)⟩, ⟨157, false, (418223/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [41, 47, 62, 64, 65, 30, 29], ⟨567, true, (63649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [41, 54, 58, 5, 20, 40], ⟨246, false, (76471/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [41, 3, 59, 10, 62, 39], ⟨256, false, (28677/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 4, 60, 11, 26, 54, 52], ⟨569, true, (13511/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [2, 54, 4, 22, 29, 21, 18], ⟨157, true, (224949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [3, 55, 5, 23, 28, 56, 1], ⟨579, true, (136263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [44, 8, 62, 24, 76, 30, 68], ⟨67, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [44, 2, 29, 65, 17, 78], ⟨27, true, (134513/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (134513/1000000)⟩, ⟨67, true, (114829/1000000)⟩, ⟨579, true, (136263/1000000)⟩, ⟨157, true, (224949/1000000)⟩, ⟨569, true, (13511/100000)⟩, ⟨256, false, (28677/50000)⟩, ⟨246, false, (76471/125000)⟩, ⟨567, true, (63649/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [45, 3, 30, 66, 42, 50], ⟨17, false, (59589/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [46, 4, 31, 67, 46], ⟨127, false, (521381/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [7, 9, 10, 68, 16, 62, 31], ⟨478, true, (13553/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 59, 11, 68, 34, 60, 5], ⟨569, true, (140197/1000000)⟩⟩, ⟨.polynomial 27, [11, 60], ⟨125, true, (181787/250000)⟩⟩, ⟨.polynomial 28, [5, 78, 71], ⟨25, true, (320513/1000000)⟩⟩, ⟨.polynomial 29, [80, 7, 64], ⟨46, true, (300829/1000000)⟩⟩, ⟨.polynomial 30, [79, 8, 63], ⟨17, true, (300829/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (300829/1000000)⟩, ⟨46, true, (300829/1000000)⟩, ⟨25, true, (320513/1000000)⟩, ⟨125, true, (181787/250000)⟩, ⟨569, true, (140197/1000000)⟩, ⟨478, true, (13553/100000)⟩, ⟨127, false, (521381/1000000)⟩, ⟨17, false, (59589/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [20, 73, 69], ⟨123, true, (201007/500000)⟩⟩, ⟨.polynomial 32, [75, 73, 11], ⟨259, true, (322263/1000000)⟩⟩, ⟨.polynomial 33, [75, 18, 66], ⟨127, true, (337761/1000000)⟩⟩, ⟨.polynomial 34, [69, 8, 65], ⟨468, true, (32153/100000)⟩⟩, ⟨.polynomial 2, [3, 26, 81, 79, 56], ⟨234, true, (136951/1000000)⟩⟩, ⟨.polynomial 3, [81, 2, 80, 79, 58], ⟨247, true, (141553/1000000)⟩⟩, ⟨.polynomial 36, [90, 38, 89, 73, 65], ⟨145, true, (7951/62500)⟩⟩, ⟨.polynomial 37, [90, 73, 89, 24, 55], ⟨147, true, (41843/250000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (41843/250000)⟩, ⟨145, true, (7951/62500)⟩, ⟨247, true, (141553/1000000)⟩, ⟨234, true, (136951/1000000)⟩, ⟨468, true, (32153/100000)⟩, ⟨127, true, (337761/1000000)⟩, ⟨259, true, (322263/1000000)⟩, ⟨123, true, (201007/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨147, true, (41843/250000)⟩, ⟨145, true, (7951/62500)⟩, ⟨247, true, (141553/1000000)⟩, ⟨234, true, (136951/1000000)⟩, ⟨468, true, (32153/100000)⟩, ⟨127, true, (337761/1000000)⟩, ⟨259, true, (322263/1000000)⟩, ⟨123, true, (201007/500000)⟩, ⟨17, true, (300829/1000000)⟩, ⟨46, true, (300829/1000000)⟩, ⟨25, true, (320513/1000000)⟩, ⟨125, true, (181787/250000)⟩, ⟨569, true, (140197/1000000)⟩, ⟨127, false, (521381/1000000)⟩, ⟨17, false, (59589/125000)⟩, ⟨67, true, (114829/1000000)⟩, ⟨579, true, (136263/1000000)⟩, ⟨157, true, (224949/1000000)⟩, ⟨256, false, (28677/50000)⟩, ⟨246, false, (76471/125000)⟩, ⟨267, true, (151761/1000000)⟩, ⟨157, false, (418223/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨56, true, (90783/500000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 24, 31, 35, 36, 50, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [58, 41, 54, 1, 35], ⟨149, true, (15157/100000)⟩⟩, ⟨.polynomial 38, [59, 41, 56, 1, 15], ⟨146, true, (168041/1000000)⟩⟩, ⟨.polynomial 39, [13, 42, 50, 19, 15], ⟨156, true, (169827/1000000)⟩⟩, ⟨.polynomial 8, [59, 8, 11, 52, 24], ⟨27, true, (71001/500000)⟩⟩, ⟨.polynomial 40, [11, 27, 49, 14, 52, 64, 39], ⟨236, true, (222117/1000000)⟩⟩, ⟨.polynomial 11, [16, 58, 46, 66, 11, 60, 33], ⟨56, true, (36917/200000)⟩⟩, ⟨.polynomial 43, [4, 55, 46, 57, 48, 17, 24], ⟨147, true, (21401/125000)⟩⟩, ⟨.polynomial 44, [66, 46, 8, 60, 65, 19, 42], ⟨469, true, (102331/500000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (102331/500000)⟩, ⟨147, true, (21401/125000)⟩, ⟨56, true, (36917/200000)⟩, ⟨236, true, (222117/1000000)⟩, ⟨27, true, (71001/500000)⟩, ⟨156, true, (169827/1000000)⟩, ⟨146, true, (168041/1000000)⟩, ⟨149, true, (15157/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [4, 64, 57], ⟨25, true, (164001/500000)⟩⟩, ⟨.polynomial 18, [4, 57, 54], ⟨123, true, (408117/1000000)⟩⟩, ⟨.polynomial 20, [12, 30, 52], ⟨246, true, (193157/500000)⟩⟩, ⟨.polynomial 42, [41, 60, 16], ⟨157, false, (408569/1000000)⟩⟩, ⟨.polynomial 22, [16, 31], ⟨248, true, (517/4000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [50, 11, 68, 22, 76, 16, 3], ⟨236, true, (224321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [39, 56, 29, 71, 38, 6], ⟨479, true, (129421/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [29, 55, 30, 70, 73, 8], ⟨146, true, (16879/100000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (16879/100000)⟩, ⟨479, true, (129421/1000000)⟩, ⟨236, true, (224321/1000000)⟩, ⟨248, true, (517/4000)⟩, ⟨157, false, (408569/1000000)⟩, ⟨246, true, (193157/500000)⟩, ⟨123, true, (408117/1000000)⟩, ⟨25, true, (164001/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [50, 55, 69, 71, 12, 21, 63], ⟨267, true, (31207/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [51, 56, 70, 72, 73, 34, 33], ⟨567, true, (32649/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [51, 63, 66, 4, 21, 50], ⟨246, false, (610181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [51, 3, 67, 8, 70, 49], ⟨256, false, (71449/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 62, 3, 22, 31, 21, 17], ⟨157, true, (228539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 63, 4, 23, 27, 64, 33], ⟨579, true, (138891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [53, 7, 69, 24, 83, 31, 75], ⟨67, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [53, 2, 28, 72, 14, 85], ⟨27, true, (71149/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (71149/500000)⟩, ⟨67, true, (115051/1000000)⟩, ⟨579, true, (138891/1000000)⟩, ⟨157, true, (228539/1000000)⟩, ⟨256, false, (71449/125000)⟩, ⟨246, false, (610181/1000000)⟩, ⟨567, true, (32649/250000)⟩, ⟨267, true, (31207/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨27, true, (71149/500000)⟩, ⟨67, true, (115051/1000000)⟩, ⟨579, true, (138891/1000000)⟩, ⟨157, true, (228539/1000000)⟩, ⟨256, false, (71449/125000)⟩, ⟨246, false, (610181/1000000)⟩, ⟨567, true, (32649/250000)⟩, ⟨267, true, (31207/200000)⟩, ⟨236, true, (224321/1000000)⟩, ⟨248, true, (517/4000)⟩, ⟨157, false, (408569/1000000)⟩, ⟨147, true, (21401/125000)⟩, ⟨56, true, (36917/200000)⟩, ⟨149, true, (15157/100000)⟩, ⟨468, true, (32153/100000)⟩, ⟨127, true, (337761/1000000)⟩, ⟨259, true, (322263/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 17, 18, 23, 28, 29, 30, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [24, 3, 15, 42, 21, 29], ⟨17, false, (237477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [25, 4, 16, 43, 25], ⟨127, false, (517791/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 8, 9, 44, 11, 39, 16], ⟨478, true, (4327/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 36, 10, 44, 19, 37, 5], ⟨569, true, (7121/50000)⟩⟩, ⟨.polynomial 27, [10, 37], ⟨125, true, (365223/500000)⟩⟩, ⟨.polynomial 28, [5, 54, 47], ⟨25, true, (164149/500000)⟩⟩, ⟨.polynomial 29, [56, 7, 41], ⟨46, true, (301051/1000000)⟩⟩, ⟨.polynomial 30, [55, 8, 40], ⟨17, true, (301051/1000000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (301051/1000000)⟩, ⟨46, true, (301051/1000000)⟩, ⟨25, true, (164149/500000)⟩, ⟨125, true, (365223/500000)⟩, ⟨569, true, (7121/50000)⟩, ⟨478, true, (4327/31250)⟩, ⟨127, false, (517791/1000000)⟩, ⟨17, false, (237477/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [16, 49, 46], ⟨123, true, (410321/1000000)⟩⟩, ⟨.polynomial 32, [51, 49, 11], ⟨259, true, (324891/1000000)⟩⟩, ⟨.polynomial 33, [51, 17, 43], ⟨127, true, (68407/200000)⟩⟩, ⟨.polynomial 34, [46, 8, 42], ⟨468, true, (20279/62500)⟩⟩, ⟨.polynomial 2, [3, 21, 57, 55, 35], ⟨234, true, (70221/500000)⟩⟩, ⟨.polynomial 3, [57, 2, 56, 55, 37], ⟨247, true, (142371/1000000)⟩⟩, ⟨.polynomial 36, [66, 27, 65, 50, 44], ⟨145, true, (1591/12500)⟩⟩, ⟨.polynomial 6, [66, 49, 62, 0, 44], ⟨149, true, (75799/500000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (75799/500000)⟩, ⟨145, true, (1591/12500)⟩, ⟨247, true, (142371/1000000)⟩, ⟨234, true, (70221/500000)⟩, ⟨468, true, (20279/62500)⟩, ⟨127, true, (68407/200000)⟩, ⟨259, true, (324891/1000000)⟩, ⟨123, true, (410321/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [67, 49, 64, 27, 15], ⟨146, true, (33883/200000)⟩⟩, ⟨.polynomial 39, [12, 50, 58, 20, 15], ⟨156, true, (86121/500000)⟩⟩, ⟨.polynomial 8, [67, 7, 10, 60, 28], ⟨27, true, (146381/1000000)⟩⟩, ⟨.polynomial 40, [10, 31, 57, 13, 60, 72, 48], ⟨236, true, (227377/1000000)⟩⟩, ⟨.polynomial 11, [15, 66, 54, 74, 10, 68, 42], ⟨56, true, (185543/1000000)⟩⟩, ⟨.polynomial 43, [4, 63, 54, 65, 56, 16, 25], ⟨147, true, (21569/125000)⟩⟩, ⟨.polynomial 45, [16, 54, 17, 68, 77, 18, 51], ⟨269, true, (169257/1000000)⟩⟩, ⟨.polynomial 44, [75, 55, 8, 69, 74, 19, 52], ⟨469, true, (6469/31250)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (6469/31250)⟩, ⟨269, true, (169257/1000000)⟩, ⟨147, true, (21569/125000)⟩, ⟨56, true, (185543/1000000)⟩, ⟨236, true, (227377/1000000)⟩, ⟨27, true, (146381/1000000)⟩, ⟨156, true, (86121/500000)⟩, ⟨146, true, (33883/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [44, 3, 28], ⟨25, false, (599963/1000000)⟩⟩, ⟨.polynomial 15, [6, 74, 67], ⟨25, true, (332381/1000000)⟩⟩, ⟨.polynomial 18, [6, 67, 64], ⟨123, true, (413377/1000000)⟩⟩, ⟨.polynomial 20, [13, 34, 62], ⟨246, true, (195703/500000)⟩⟩, ⟨.polynomial 42, [52, 70, 17], ⟨157, false, (80859/200000)⟩⟩, ⟨.polynomial 47, [70, 6, 61], ⟨129, true, (355257/1000000)⟩⟩, ⟨.polynomial 22, [18, 35], ⟨248, true, (130933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [6, 73, 80, 12, 78, 1, 65], ⟨179, true, (40621/250000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (40621/250000)⟩, ⟨248, true, (130933/1000000)⟩, ⟨129, true, (355257/1000000)⟩, ⟨157, false, (80859/200000)⟩, ⟨246, true, (195703/500000)⟩, ⟨123, true, (413377/1000000)⟩, ⟨25, true, (332381/1000000)⟩, ⟨25, false, (599963/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [51, 67, 33, 82, 50, 8], ⟨479, true, (129877/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [32, 66, 34, 81, 84, 11], ⟨146, true, (84839/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [62, 66, 80, 82, 15, 23, 74], ⟨267, true, (39473/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [63, 67, 81, 83, 84, 38, 37], ⟨567, true, (131931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [63, 74, 77, 16, 23, 62], ⟨246, false, (609689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [63, 3, 78, 9, 81, 61], ⟨256, false, (285371/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 73, 3, 24, 33, 23, 20], ⟨157, true, (28723/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 74, 4, 25, 29, 75, 35], ⟨579, true, (17489/125000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (17489/125000)⟩, ⟨157, true, (28723/125000)⟩, ⟨256, false, (285371/500000)⟩, ⟨246, false, (609689/1000000)⟩, ⟨567, true, (131931/1000000)⟩, ⟨267, true, (39473/250000)⟩, ⟨146, true, (84839/500000)⟩, ⟨479, true, (129877/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨579, true, (17489/125000)⟩, ⟨157, true, (28723/125000)⟩, ⟨256, false, (285371/500000)⟩, ⟨246, false, (609689/1000000)⟩, ⟨567, true, (131931/1000000)⟩, ⟨267, true, (39473/250000)⟩, ⟨479, true, (129877/1000000)⟩, ⟨179, true, (40621/250000)⟩, ⟨248, true, (130933/1000000)⟩, ⟨129, true, (355257/1000000)⟩, ⟨157, false, (80859/200000)⟩, ⟨123, true, (413377/1000000)⟩, ⟨25, true, (332381/1000000)⟩, ⟨269, true, (169257/1000000)⟩, ⟨147, true, (21569/125000)⟩, ⟨56, true, (185543/1000000)⟩, ⟨149, true, (75799/500000)⟩, ⟨247, true, (142371/1000000)⟩, ⟨468, true, (20279/62500)⟩, ⟨127, true, (68407/200000)⟩, ⟨259, true, (324891/1000000)⟩, ⟨46, true, (301051/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨46, false, (478277/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 24, 26, 28, 29, 30, 33, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [30, 6, 44, 17, 57, 21, 50], ⟨67, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [30, 2, 20, 47, 27, 35], ⟨17, false, (59293/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [31, 3, 21, 48, 31], ⟨127, false, (258273/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 7, 8, 49, 11, 44, 21], ⟨478, true, (34871/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 41, 9, 49, 24, 42, 4], ⟨569, true, (35799/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [2, 42, 10, 50, 14, 12], ⟨169, true, (18643/200000)⟩⟩, ⟨.polynomial 27, [10, 43], ⟨125, true, (731781/1000000)⟩⟩, ⟨.polynomial 29, [60, 6, 46], ⟨46, true, (12043/40000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (12043/40000)⟩, ⟨125, true, (731781/1000000)⟩, ⟨169, true, (18643/200000)⟩, ⟨569, true, (35799/250000)⟩, ⟨478, true, (34871/250000)⟩, ⟨127, false, (258273/500000)⟩, ⟨17, false, (59293/125000)⟩, ⟨67, true, (4603/40000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [59, 7, 45], ⟨17, true, (12043/40000)⟩⟩, ⟨.polynomial 48, [60, 59, 3], ⟨19, true, (55843/200000)⟩⟩, ⟨.polynomial 32, [56, 54, 10], ⟨259, true, (40739/125000)⟩⟩, ⟨.polynomial 33, [56, 16, 48], ⟨127, true, (85973/250000)⟩⟩, ⟨.polynomial 49, [57, 25, 6], ⟨129, true, (22217/62500)⟩⟩, ⟨.polynomial 34, [52, 9, 49], ⟨468, true, (81371/250000)⟩⟩, ⟨.polynomial 2, [25, 22, 63, 61, 42], ⟨234, true, (28349/200000)⟩⟩, ⟨.polynomial 3, [63, 3, 62, 61, 44], ⟨247, true, (142727/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (142727/1000000)⟩, ⟨234, true, (28349/200000)⟩, ⟨468, true, (81371/250000)⟩, ⟨129, true, (22217/62500)⟩, ⟨127, true, (85973/250000)⟩, ⟨259, true, (40739/125000)⟩, ⟨19, true, (55843/200000)⟩, ⟨17, true, (12043/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [71, 32, 70, 56, 51], ⟨145, true, (127289/1000000)⟩⟩, ⟨.polynomial 6, [71, 55, 7, 0, 51], ⟨149, true, (151643/1000000)⟩⟩, ⟨.polynomial 38, [72, 55, 69, 32, 16], ⟨146, true, (21237/125000)⟩⟩, ⟨.polynomial 39, [12, 56, 64, 20, 16], ⟨156, true, (86561/500000)⟩⟩, ⟨.polynomial 50, [65, 27, 7, 57, 17], ⟨169, true, (93253/1000000)⟩⟩, ⟨.polynomial 8, [73, 9, 12, 67, 31], ⟨27, true, (148361/1000000)⟩⟩, ⟨.polynomial 40, [33, 37, 64, 34, 67, 78, 56], ⟨236, true, (229407/1000000)⟩⟩, ⟨.polynomial 11, [16, 73, 61, 80, 12, 74, 50], ⟨56, true, (185923/1000000)⟩⟩]
def state23 : List Endpoint := [⟨56, true, (185923/1000000)⟩, ⟨236, true, (229407/1000000)⟩, ⟨27, true, (148361/1000000)⟩, ⟨169, true, (93253/1000000)⟩, ⟨156, true, (86561/500000)⟩, ⟨146, true, (21237/125000)⟩, ⟨149, true, (151643/1000000)⟩, ⟨145, true, (127289/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [5, 70, 61, 72, 63, 17, 26], ⟨147, true, (34621/200000)⟩⟩, ⟨.polynomial 45, [37, 4, 18, 75, 83, 20, 59], ⟨269, true, (170257/1000000)⟩⟩, ⟨.polynomial 44, [81, 5, 9, 76, 80, 21, 60], ⟨469, true, (51983/250000)⟩⟩, ⟨.polynomial 46, [52, 3, 29], ⟨25, false, (598733/1000000)⟩⟩, ⟨.polynomial 15, [6, 80, 74], ⟨25, true, (334361/1000000)⟩⟩, ⟨.polynomial 51, [80, 79, 8], ⟨19, true, (279253/1000000)⟩⟩, ⟨.polynomial 18, [7, 75, 72], ⟨123, true, (415407/1000000)⟩⟩, ⟨.polynomial 20, [15, 36, 70], ⟨246, true, (393619/1000000)⟩⟩]
def state24 : List Endpoint := [⟨246, true, (393619/1000000)⟩, ⟨123, true, (415407/1000000)⟩, ⟨19, true, (279253/1000000)⟩, ⟨25, true, (334361/1000000)⟩, ⟨25, false, (598733/1000000)⟩, ⟨469, true, (51983/250000)⟩, ⟨269, true, (170257/1000000)⟩, ⟨147, true, (34621/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [61, 78, 20], ⟨157, false, (201219/500000)⟩⟩, ⟨.polynomial 47, [78, 7, 12], ⟨129, true, (35651/100000)⟩⟩, ⟨.polynomial 22, [20, 37], ⟨248, true, (131501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [7, 81, 87, 13, 5, 1, 73], ⟨179, true, (8143/50000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [60, 75, 35, 89, 59, 9], ⟨479, true, (130057/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [35, 74, 36, 88, 91, 12], ⟨146, true, (42501/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [71, 17, 88, 89, 16, 26, 82], ⟨267, true, (158747/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [72, 18, 89, 90, 91, 40, 39], ⟨567, true, (132417/1000000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (132417/1000000)⟩, ⟨267, true, (158747/1000000)⟩, ⟨146, true, (42501/250000)⟩, ⟨479, true, (130057/1000000)⟩, ⟨179, true, (8143/50000)⟩, ⟨248, true, (131501/1000000)⟩, ⟨129, true, (35651/100000)⟩, ⟨157, false, (201219/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨567, true, (132417/1000000)⟩, ⟨267, true, (158747/1000000)⟩, ⟨146, true, (42501/250000)⟩, ⟨479, true, (130057/1000000)⟩, ⟨179, true, (8143/50000)⟩, ⟨248, true, (131501/1000000)⟩, ⟨129, true, (35651/100000)⟩, ⟨157, false, (201219/500000)⟩, ⟨246, true, (393619/1000000)⟩, ⟨123, true, (415407/1000000)⟩, ⟨25, true, (334361/1000000)⟩, ⟨269, true, (170257/1000000)⟩, ⟨147, true, (34621/200000)⟩, ⟨56, true, (185923/1000000)⟩, ⟨236, true, (229407/1000000)⟩, ⟨156, true, (86561/500000)⟩, ⟨149, true, (151643/1000000)⟩, ⟨145, true, (127289/1000000)⟩, ⟨247, true, (142727/1000000)⟩, ⟨234, true, (28349/200000)⟩, ⟨468, true, (81371/250000)⟩, ⟨127, true, (85973/250000)⟩, ⟨259, true, (40739/125000)⟩, ⟨46, true, (12043/40000)⟩, ⟨125, true, (731781/1000000)⟩, ⟨569, true, (35799/250000)⟩, ⟨24, false, (86299/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 28, 29, 32, 33, 35, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [34, 44, 47, 14, 19, 33], ⟨246, false, (121901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [34, 3, 48, 9, 51, 32], ⟨256, false, (57043/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 43, 3, 20, 26, 19, 17], ⟨157, true, (14391/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 44, 4, 21, 25, 45, 28], ⟨579, true, (35073/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [36, 7, 50, 22, 62, 27, 56], ⟨67, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [36, 2, 26, 53, 33, 41], ⟨17, false, (474113/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [37, 3, 27, 54, 37], ⟨127, false, (258037/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 7, 8, 55, 12, 50, 27], ⟨478, true, (437/3125)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (437/3125)⟩, ⟨127, false, (258037/500000)⟩, ⟨17, false, (474113/1000000)⟩, ⟨67, true, (115077/1000000)⟩, ⟨579, true, (35073/250000)⟩, ⟨157, true, (14391/62500)⟩, ⟨256, false, (57043/100000)⟩, ⟨246, false, (121901/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 47, 9, 55, 30, 48, 4], ⟨569, true, (71747/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [2, 48, 10, 56, 15, 13], ⟨169, true, (93593/1000000)⟩⟩, ⟨.polynomial 27, [10, 49], ⟨125, true, (732267/1000000)⟩⟩, ⟨.polynomial 30, [64, 6, 50], ⟨17, true, (301077/1000000)⟩⟩, ⟨.polynomial 48, [65, 64, 2], ⟨19, true, (279593/1000000)⟩⟩, ⟨.polynomial 32, [61, 59, 9], ⟨259, true, (81573/250000)⟩⟩, ⟨.polynomial 33, [61, 15, 53], ⟨127, true, (344747/1000000)⟩⟩, ⟨.polynomial 49, [62, 26, 5], ⟨129, true, (7137/20000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (7137/20000)⟩, ⟨127, true, (344747/1000000)⟩, ⟨259, true, (81573/250000)⟩, ⟨19, true, (279593/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨125, true, (732267/1000000)⟩, ⟨169, true, (93593/1000000)⟩, ⟨569, true, (71747/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [57, 8, 54], ⟨468, true, (4073/12500)⟩⟩, ⟨.polynomial 2, [26, 22, 68, 66, 47], ⟨234, true, (17793/125000)⟩⟩, ⟨.polynomial 3, [68, 3, 67, 66, 49], ⟨247, true, (142891/1000000)⟩⟩, ⟨.polynomial 36, [75, 35, 74, 61, 56], ⟨145, true, (15913/125000)⟩⟩, ⟨.polynomial 6, [75, 60, 7, 0, 56], ⟨149, true, (75861/500000)⟩⟩, ⟨.polynomial 38, [76, 60, 74, 33, 15], ⟨146, true, (170087/1000000)⟩⟩, ⟨.polynomial 39, [11, 61, 69, 19, 15], ⟨156, true, (173453/1000000)⟩⟩, ⟨.polynomial 50, [70, 27, 7, 62, 16], ⟨169, true, (18731/200000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (18731/200000)⟩, ⟨156, true, (173453/1000000)⟩, ⟨146, true, (170087/1000000)⟩, ⟨149, true, (75861/500000)⟩, ⟨145, true, (15913/125000)⟩, ⟨247, true, (142891/1000000)⟩, ⟨234, true, (17793/125000)⟩, ⟨468, true, (4073/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [78, 9, 12, 72, 31], ⟨27, true, (37311/250000)⟩⟩, ⟨.polynomial 40, [34, 38, 69, 35, 72, 82, 61], ⟨236, true, (46099/200000)⟩⟩, ⟨.polynomial 11, [15, 78, 66, 84, 12, 79, 55], ⟨56, true, (186063/1000000)⟩⟩, ⟨.polynomial 43, [5, 75, 66, 77, 68, 16, 25], ⟨147, true, (17331/100000)⟩⟩, ⟨.polynomial 45, [38, 4, 17, 80, 87, 19, 64], ⟨269, true, (170851/1000000)⟩⟩, ⟨.polynomial 46, [56, 2, 27], ⟨25, false, (598281/1000000)⟩⟩, ⟨.polynomial 15, [5, 84, 78], ⟨25, true, (83811/250000)⟩⟩, ⟨.polynomial 51, [84, 83, 7], ⟨19, true, (55931/200000)⟩⟩]
def state29 : List Endpoint := [⟨19, true, (55931/200000)⟩, ⟨25, true, (83811/250000)⟩, ⟨25, false, (598281/1000000)⟩, ⟨269, true, (170851/1000000)⟩, ⟨147, true, (17331/100000)⟩, ⟨56, true, (186063/1000000)⟩, ⟨236, true, (46099/200000)⟩, ⟨27, true, (37311/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨19, true, (55931/200000)⟩, ⟨25, true, (83811/250000)⟩, ⟨25, false, (598281/1000000)⟩, ⟨269, true, (170851/1000000)⟩, ⟨147, true, (17331/100000)⟩, ⟨56, true, (186063/1000000)⟩, ⟨236, true, (46099/200000)⟩, ⟨27, true, (37311/250000)⟩, ⟨169, true, (18731/200000)⟩, ⟨156, true, (173453/1000000)⟩, ⟨149, true, (75861/500000)⟩, ⟨145, true, (15913/125000)⟩, ⟨247, true, (142891/1000000)⟩, ⟨234, true, (17793/125000)⟩, ⟨468, true, (4073/12500)⟩, ⟨127, true, (344747/1000000)⟩, ⟨259, true, (81573/250000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨125, true, (732267/1000000)⟩, ⟨569, true, (71747/500000)⟩, ⟨17, false, (474113/1000000)⟩, ⟨67, true, (115077/1000000)⟩, ⟨579, true, (35073/250000)⟩, ⟨157, true, (14391/62500)⟩, ⟨246, false, (121901/200000)⟩, ⟨267, true, (158747/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 26, 27, 28, 29, 31, 33, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [6, 46, 43], ⟨123, true, (83299/200000)⟩⟩, ⟨.polynomial 20, [13, 26, 41], ⟨246, true, (197319/500000)⟩⟩, ⟨.polynomial 42, [33, 49, 17], ⟨157, false, (401583/1000000)⟩⟩, ⟨.polynomial 47, [49, 6, 11], ⟨129, true, (178753/500000)⟩⟩, ⟨.polynomial 22, [18, 28], ⟨248, true, (16463/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [7, 52, 58, 12, 5, 1, 44], ⟨179, true, (16313/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [26, 44, 27, 58, 60, 10], ⟨146, true, (170127/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [41, 15, 58, 59, 14, 22, 52], ⟨267, true, (159173/1000000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (159173/1000000)⟩, ⟨146, true, (170127/1000000)⟩, ⟨179, true, (16313/100000)⟩, ⟨248, true, (16463/125000)⟩, ⟨129, true, (178753/500000)⟩, ⟨157, false, (401583/1000000)⟩, ⟨246, true, (197319/500000)⟩, ⟨123, true, (83299/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [42, 16, 59, 60, 61, 31, 30], ⟨567, true, (663/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [42, 52, 55, 15, 22, 41], ⟨246, false, (609421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [42, 3, 56, 8, 59, 41], ⟨256, false, (71289/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 51, 3, 23, 29, 22, 20], ⟨157, true, (57611/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 52, 4, 24, 28, 53, 31], ⟨579, true, (3511/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [44, 1, 28, 60, 41, 48], ⟨17, false, (474021/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [45, 2, 29, 61, 45], ⟨127, false, (257943/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 6, 7, 62, 10, 57, 29], ⟨478, true, (139967/1000000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (139967/1000000)⟩, ⟨127, false, (257943/500000)⟩, ⟨17, false, (474021/1000000)⟩, ⟨579, true, (3511/25000)⟩, ⟨157, true, (57611/250000)⟩, ⟨256, false, (71289/125000)⟩, ⟨246, false, (609421/1000000)⟩, ⟨567, true, (663/5000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 54, 8, 62, 32, 55, 3], ⟨569, true, (17951/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [2, 55, 9, 63, 13, 11], ⟨169, true, (2933/31250)⟩⟩, ⟨.polynomial 27, [9, 56], ⟨125, true, (14649/20000)⟩⟩, ⟨.polynomial 48, [71, 70, 1], ⟨19, true, (17491/62500)⟩⟩, ⟨.polynomial 32, [67, 65, 7], ⟨259, true, (8161/25000)⟩⟩, ⟨.polynomial 33, [67, 13, 59], ⟨127, true, (345173/1000000)⟩⟩, ⟨.polynomial 49, [68, 25, 4], ⟨129, true, (357707/1000000)⟩⟩, ⟨.polynomial 34, [63, 7, 60], ⟨468, true, (325967/1000000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (325967/1000000)⟩, ⟨129, true, (357707/1000000)⟩, ⟨127, true, (345173/1000000)⟩, ⟨259, true, (8161/25000)⟩, ⟨19, true, (17491/62500)⟩, ⟨125, true, (14649/20000)⟩, ⟨169, true, (2933/31250)⟩, ⟨569, true, (17951/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 2, [23, 19, 74, 72, 54], ⟨234, true, (17827/125000)⟩⟩, ⟨.polynomial 3, [74, 3, 73, 72, 56], ⟨247, true, (35743/250000)⟩⟩, ⟨.polynomial 36, [81, 36, 80, 67, 62], ⟨145, true, (12733/100000)⟩⟩, ⟨.polynomial 6, [81, 66, 7, 0, 62], ⟨149, true, (18973/125000)⟩⟩, ⟨.polynomial 38, [82, 66, 80, 32, 14], ⟨146, true, (2127/12500)⟩⟩, ⟨.polynomial 39, [10, 67, 75, 17, 14], ⟨156, true, (173583/1000000)⟩⟩, ⟨.polynomial 50, [76, 24, 7, 68, 15], ⟨169, true, (23473/250000)⟩⟩, ⟨.polynomial 8, [84, 9, 48, 78, 28], ⟨27, true, (7483/50000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (7483/50000)⟩, ⟨169, true, (23473/250000)⟩, ⟨156, true, (173583/1000000)⟩, ⟨146, true, (2127/12500)⟩, ⟨149, true, (18973/125000)⟩, ⟨145, true, (12733/100000)⟩, ⟨247, true, (35743/250000)⟩, ⟨234, true, (17827/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨27, true, (7483/50000)⟩, ⟨169, true, (23473/250000)⟩, ⟨156, true, (173583/1000000)⟩, ⟨146, true, (2127/12500)⟩, ⟨149, true, (18973/125000)⟩, ⟨145, true, (12733/100000)⟩, ⟨247, true, (35743/250000)⟩, ⟨234, true, (17827/125000)⟩, ⟨468, true, (325967/1000000)⟩, ⟨127, true, (345173/1000000)⟩, ⟨259, true, (8161/25000)⟩, ⟨125, true, (14649/20000)⟩, ⟨569, true, (17951/125000)⟩, ⟨17, false, (474021/1000000)⟩, ⟨579, true, (3511/25000)⟩, ⟨157, true, (57611/250000)⟩, ⟨256, false, (71289/125000)⟩, ⟨246, false, (609421/1000000)⟩, ⟨267, true, (159173/1000000)⟩, ⟨123, true, (83299/200000)⟩, ⟨25, true, (83811/250000)⟩, ⟨56, true, (186063/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨67, true, (115077/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 18, 19, 20, 21, 22, 24, 31, 33, 37, 49, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [19, 21, 41, 20, 44, 54, 33], ⟨236, true, (46203/200000)⟩⟩, ⟨.polynomial 11, [12, 50, 38, 56, 11, 51, 28], ⟨56, true, (186117/1000000)⟩⟩, ⟨.polynomial 43, [5, 47, 38, 49, 40, 13, 18], ⟨147, true, (173387/1000000)⟩⟩, ⟨.polynomial 45, [23, 4, 14, 52, 59, 15, 36], ⟨269, true, (171139/1000000)⟩⟩, ⟨.polynomial 46, [29, 2, 20], ⟨25, false, (598109/1000000)⟩⟩, ⟨.polynomial 15, [5, 56, 50], ⟨25, true, (16783/50000)⟩⟩, ⟨.polynomial 51, [56, 55, 7], ⟨19, true, (69973/250000)⟩⟩, ⟨.polynomial 18, [6, 51, 48], ⟨123, true, (83403/200000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (83403/200000)⟩, ⟨19, true, (69973/250000)⟩, ⟨25, true, (16783/50000)⟩, ⟨25, false, (598109/1000000)⟩, ⟨269, true, (171139/1000000)⟩, ⟨147, true, (173387/1000000)⟩, ⟨56, true, (186117/1000000)⟩, ⟨236, true, (46203/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [14, 26, 46], ⟨246, true, (79029/200000)⟩⟩, ⟨.polynomial 42, [38, 54, 18], ⟨157, false, (401157/1000000)⟩⟩, ⟨.polynomial 47, [54, 6, 11], ⟨129, true, (358031/1000000)⟩⟩, ⟨.polynomial 22, [19, 28], ⟨248, true, (65891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [7, 57, 63, 12, 5, 1, 49], ⟨179, true, (163269/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [26, 49, 36, 63, 65, 10], ⟨146, true, (6807/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [46, 15, 63, 64, 14, 23, 57], ⟨267, true, (31877/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [47, 16, 64, 65, 66, 30, 29], ⟨567, true, (2073/15625)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (2073/15625)⟩, ⟨267, true, (31877/200000)⟩, ⟨146, true, (6807/40000)⟩, ⟨179, true, (163269/1000000)⟩, ⟨248, true, (65891/500000)⟩, ⟨129, true, (358031/1000000)⟩, ⟨157, false, (401157/1000000)⟩, ⟨246, true, (79029/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [47, 57, 60, 15, 23, 46], ⟨246, false, (304691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [47, 3, 61, 8, 64, 46], ⟨256, false, (285133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 56, 3, 24, 29, 23, 20], ⟨157, true, (230531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 57, 4, 25, 29, 58, 31], ⟨579, true, (140499/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [49, 1, 29, 65, 46, 53], ⟨17, false, (473979/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [50, 2, 30, 66, 50], ⟨127, false, (515799/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [4, 6, 7, 67, 10, 62, 30], ⟨478, true, (28003/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 59, 8, 67, 33, 60, 3], ⟨569, true, (71827/500000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (71827/500000)⟩, ⟨478, true, (28003/200000)⟩, ⟨127, false, (515799/1000000)⟩, ⟨17, false, (473979/1000000)⟩, ⟨579, true, (140499/1000000)⟩, ⟨157, true, (230531/1000000)⟩, ⟨256, false, (285133/500000)⟩, ⟨246, false, (304691/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [2, 60, 9, 68, 13, 11], ⟨169, true, (93991/1000000)⟩⟩, ⟨.polynomial 27, [9, 61], ⟨125, true, (366261/500000)⟩⟩, ⟨.polynomial 48, [76, 75, 1], ⟨19, true, (279991/1000000)⟩⟩, ⟨.polynomial 32, [72, 70, 7], ⟨259, true, (326499/1000000)⟩⟩, ⟨.polynomial 33, [72, 13, 64], ⟨127, true, (69077/200000)⟩⟩, ⟨.polynomial 49, [73, 25, 4], ⟨129, true, (35813/100000)⟩⟩, ⟨.polynomial 34, [68, 7, 65], ⟨468, true, (65203/200000)⟩⟩, ⟨.polynomial 2, [23, 19, 79, 77, 59], ⟨234, true, (142737/1000000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (142737/1000000)⟩, ⟨468, true, (65203/200000)⟩, ⟨129, true, (35813/100000)⟩, ⟨127, true, (69077/200000)⟩, ⟨259, true, (326499/1000000)⟩, ⟨19, true, (279991/1000000)⟩, ⟨125, true, (366261/500000)⟩, ⟨169, true, (93991/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨234, true, (142737/1000000)⟩, ⟨468, true, (65203/200000)⟩, ⟨129, true, (35813/100000)⟩, ⟨127, true, (69077/200000)⟩, ⟨259, true, (326499/1000000)⟩, ⟨19, true, (279991/1000000)⟩, ⟨125, true, (366261/500000)⟩, ⟨569, true, (71827/500000)⟩, ⟨127, false, (515799/1000000)⟩, ⟨17, false, (473979/1000000)⟩, ⟨579, true, (140499/1000000)⟩, ⟨157, true, (230531/1000000)⟩, ⟨256, false, (285133/500000)⟩, ⟨246, false, (304691/500000)⟩, ⟨267, true, (31877/200000)⟩, ⟨179, true, (163269/1000000)⟩, ⟨157, false, (401157/1000000)⟩, ⟨123, true, (83403/200000)⟩, ⟨25, true, (16783/50000)⟩, ⟨147, true, (173387/1000000)⟩, ⟨56, true, (186117/1000000)⟩, ⟨149, true, (18973/125000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨67, true, (115077/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 29, 30, 36, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [44, 3, 43, 42, 28], ⟨247, true, (143013/1000000)⟩⟩, ⟨.polynomial 36, [51, 22, 50, 38, 34], ⟨145, true, (127351/1000000)⟩⟩, ⟨.polynomial 6, [51, 37, 7, 0, 34], ⟨149, true, (151819/1000000)⟩⟩, ⟨.polynomial 38, [52, 37, 50, 22, 12], ⟨146, true, (170191/1000000)⟩⟩, ⟨.polynomial 39, [10, 38, 45, 15, 12], ⟨156, true, (173641/1000000)⟩⟩, ⟨.polynomial 50, [46, 20, 7, 39, 13], ⟨169, true, (94009/1000000)⟩⟩, ⟨.polynomial 8, [54, 9, 28, 48, 22], ⟨27, true, (37467/250000)⟩⟩, ⟨.polynomial 40, [24, 27, 45, 25, 48, 58, 39], ⟨236, true, (115627/500000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (115627/500000)⟩, ⟨27, true, (37467/250000)⟩, ⟨169, true, (94009/1000000)⟩, ⟨156, true, (173641/1000000)⟩, ⟨146, true, (170191/1000000)⟩, ⟨149, true, (151819/1000000)⟩, ⟨145, true, (127351/1000000)⟩, ⟨247, true, (143013/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [14, 54, 43, 60, 12, 55, 34], ⟨56, true, (93069/500000)⟩⟩, ⟨.polynomial 43, [5, 51, 43, 53, 45, 15, 21], ⟨147, true, (86709/500000)⟩⟩, ⟨.polynomial 45, [28, 4, 16, 56, 63, 17, 42], ⟨269, true, (85637/500000)⟩⟩, ⟨.polynomial 46, [36, 2, 23], ⟨25, false, (299021/500000)⟩⟩, ⟨.polynomial 15, [5, 60, 54], ⟨25, true, (83967/250000)⟩⟩, ⟨.polynomial 51, [60, 59, 7], ⟨19, true, (280009/1000000)⟩⟩, ⟨.polynomial 18, [6, 55, 52], ⟨123, true, (208627/500000)⟩⟩, ⟨.polynomial 20, [14, 29, 51], ⟨246, true, (197699/500000)⟩⟩]
def state39 : List Endpoint := [⟨246, true, (197699/500000)⟩, ⟨123, true, (208627/500000)⟩, ⟨19, true, (280009/1000000)⟩, ⟨25, true, (83967/250000)⟩, ⟨25, false, (299021/500000)⟩, ⟨269, true, (85637/500000)⟩, ⟨147, true, (86709/500000)⟩, ⟨56, true, (93069/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [44, 58, 19], ⟨157, false, (80189/200000)⟩⟩, ⟨.polynomial 47, [58, 6, 11], ⟨129, true, (358283/1000000)⟩⟩, ⟨.polynomial 22, [19, 31], ⟨248, true, (131813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [7, 61, 67, 12, 5, 1, 54], ⟨179, true, (81667/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [29, 54, 43, 67, 69, 10], ⟨146, true, (170197/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [52, 15, 67, 68, 14, 24, 61], ⟨267, true, (159491/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [53, 16, 68, 69, 70, 33, 32], ⟨567, true, (132703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [53, 61, 64, 15, 23, 52], ⟨246, false, (121873/200000)⟩⟩]
def state40 : List Endpoint := [⟨246, false, (121873/200000)⟩, ⟨567, true, (132703/1000000)⟩, ⟨267, true, (159491/1000000)⟩, ⟨146, true, (170197/1000000)⟩, ⟨179, true, (81667/500000)⟩, ⟨248, true, (131813/1000000)⟩, ⟨129, true, (358283/1000000)⟩, ⟨157, false, (80189/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [53, 3, 65, 8, 68, 52], ⟨256, false, (114049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [1, 61, 3, 24, 31, 23, 20], ⟨157, true, (115287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [2, 62, 4, 25, 30, 63, 33], ⟨579, true, (35131/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [55, 1, 30, 69, 55], ⟨127, false, (128939/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [0, 62, 6, 69, 32, 63, 1], ⟨569, true, (143673/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [1, 63, 7, 70, 11, 9], ⟨169, true, (11757/125000)⟩⟩, ⟨.polynomial 27, [7, 64], ⟨125, true, (732553/1000000)⟩⟩, ⟨.polynomial 48, [78, 77, 1], ⟨19, true, (35007/125000)⟩⟩]
def state41 : List Endpoint := [⟨19, true, (35007/125000)⟩, ⟨125, true, (732553/1000000)⟩, ⟨169, true, (11757/125000)⟩, ⟨569, true, (143673/1000000)⟩, ⟨127, false, (128939/250000)⟩, ⟨579, true, (35131/250000)⟩, ⟨157, true, (115287/500000)⟩, ⟨256, false, (114049/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨19, true, (35007/125000)⟩, ⟨125, true, (732553/1000000)⟩, ⟨169, true, (11757/125000)⟩, ⟨569, true, (143673/1000000)⟩, ⟨127, false, (128939/250000)⟩, ⟨579, true, (35131/250000)⟩, ⟨157, true, (115287/500000)⟩, ⟨256, false, (114049/200000)⟩, ⟨267, true, (159491/1000000)⟩, ⟨179, true, (81667/500000)⟩, ⟨248, true, (131813/1000000)⟩, ⟨157, false, (80189/200000)⟩, ⟨123, true, (208627/500000)⟩, ⟨25, true, (83967/250000)⟩, ⟨269, true, (85637/500000)⟩, ⟨56, true, (93069/500000)⟩, ⟨149, true, (151819/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 15, 17, 19, 21, 23, 29, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [36, 34, 5], ⟨259, true, (81631/250000)⟩⟩, ⟨.polynomial 33, [36, 9, 29], ⟨127, true, (345491/1000000)⟩⟩, ⟨.polynomial 49, [37, 16, 4], ⟨129, true, (35833/100000)⟩⟩, ⟨.polynomial 2, [15, 13, 42, 40, 24], ⟨234, true, (14279/100000)⟩⟩, ⟨.polynomial 3, [42, 2, 41, 40, 26], ⟨247, true, (143033/1000000)⟩⟩, ⟨.polynomial 36, [49, 21, 48, 36, 32], ⟨145, true, (63681/500000)⟩⟩, ⟨.polynomial 6, [49, 35, 6, 0, 32], ⟨149, true, (37959/250000)⟩⟩, ⟨.polynomial 39, [8, 35, 42, 13, 11], ⟨156, true, (43417/250000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (43417/250000)⟩, ⟨149, true, (37959/250000)⟩, ⟨145, true, (63681/500000)⟩, ⟨247, true, (143033/1000000)⟩, ⟨234, true, (14279/100000)⟩, ⟨129, true, (35833/100000)⟩, ⟨127, true, (345491/1000000)⟩, ⟨259, true, (81631/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [43, 17, 5, 36, 12], ⟨169, true, (18813/200000)⟩⟩, ⟨.polynomial 8, [51, 7, 26, 45, 20], ⟨27, true, (37493/250000)⟩⟩, ⟨.polynomial 40, [22, 25, 42, 23, 45, 55, 36], ⟨236, true, (57841/250000)⟩⟩, ⟨.polynomial 11, [12, 51, 40, 57, 10, 52, 31], ⟨56, true, (186147/1000000)⟩⟩, ⟨.polynomial 45, [25, 3, 13, 52, 59, 15, 38], ⟨269, true, (171339/1000000)⟩⟩, ⟨.polynomial 46, [32, 1, 20], ⟨25, false, (149503/250000)⟩⟩, ⟨.polynomial 15, [4, 56, 50], ⟨25, true, (83993/250000)⟩⟩, ⟨.polynomial 51, [56, 55, 6], ⟨19, true, (56013/200000)⟩⟩]
def state43 : List Endpoint := [⟨19, true, (56013/200000)⟩, ⟨25, true, (83993/250000)⟩, ⟨25, false, (149503/250000)⟩, ⟨269, true, (171339/1000000)⟩, ⟨56, true, (186147/1000000)⟩, ⟨236, true, (57841/250000)⟩, ⟨27, true, (37493/250000)⟩, ⟨169, true, (18813/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 18, [5, 51, 48], ⟨123, true, (104341/250000)⟩⟩, ⟨.polynomial 47, [52, 4, 8], ⟨129, true, (89601/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [4, 54, 60, 8, 2, 0, 47], ⟨179, true, (32673/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [44, 10, 59, 60, 9, 17, 53], ⟨267, true, (19943/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,7, true⟩, [45, 11, 60, 61, 62, 26, 25], ⟨567, true, (66359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [45, 53, 56, 10, 17, 44], ⟨246, false, (304679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [0, 52, 2, 17, 23, 16, 14], ⟨157, true, (46119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [1, 53, 3, 18, 22, 54, 26], ⟨579, true, (70267/500000)⟩⟩]
def state44 : List Endpoint := [⟨579, true, (70267/500000)⟩, ⟨157, true, (46119/200000)⟩, ⟨246, false, (304679/500000)⟩, ⟨567, true, (66359/500000)⟩, ⟨267, true, (19943/125000)⟩, ⟨179, true, (32673/200000)⟩, ⟨129, true, (89601/250000)⟩, ⟨123, true, (104341/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨579, true, (70267/500000)⟩, ⟨157, true, (46119/200000)⟩, ⟨567, true, (66359/500000)⟩, ⟨267, true, (19943/125000)⟩, ⟨179, true, (32673/200000)⟩, ⟨129, true, (89601/250000)⟩, ⟨123, true, (104341/250000)⟩, ⟨25, true, (83993/250000)⟩, ⟨269, true, (171339/1000000)⟩, ⟨56, true, (186147/1000000)⟩, ⟨149, true, (37959/250000)⟩, ⟨127, true, (345491/1000000)⟩, ⟨24, false, (86299/200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22, 42, 44, 46, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 64, 65, 67, 68, 69, 70] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [14, 1, 11, 24, 14], ⟨127, false, (103147/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [0, 18, 4, 24, 6, 5], ⟨169, true, (11761/125000)⟩⟩, ⟨.polynomial 27, [4, 19], ⟨125, true, (91571/125000)⟩⟩, ⟨.polynomial 48, [29, 28, 1], ⟨19, true, (35011/125000)⟩⟩, ⟨.polynomial 32, [28, 26, 4], ⟨259, true, (163267/500000)⟩⟩, ⟨.polynomial 49, [28, 13, 3], ⟨129, true, (358427/1000000)⟩⟩, ⟨.polynomial 36, [34, 16, 33, 25, 22], ⟨145, true, (15921/125000)⟩⟩, ⟨.polynomial 6, [34, 25, 3, 0, 22], ⟨149, true, (30369/200000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (30369/200000)⟩, ⟨145, true, (15921/125000)⟩, ⟨129, true, (358427/1000000)⟩, ⟨259, true, (163267/500000)⟩, ⟨19, true, (35011/125000)⟩, ⟨125, true, (91571/125000)⟩, ⟨169, true, (11761/125000)⟩, ⟨127, false, (103147/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [5, 25, 31, 9, 7], ⟨156, true, (86841/500000)⟩⟩, ⟨.polynomial 50, [32, 13, 3, 26, 8], ⟨169, true, (23523/250000)⟩⟩, ⟨.polynomial 40, [16, 19, 30, 17, 33, 39, 25], ⟨236, true, (46283/200000)⟩⟩, ⟨.polynomial 11, [8, 36, 29, 41, 6, 37, 24], ⟨56, true, (186151/1000000)⟩⟩, ⟨.polynomial 17, [0, 38, 3], ⟨15, true, (452833/1000000)⟩⟩, ⟨.polynomial 51, [39, 38, 3], ⟨19, true, (70023/250000)⟩⟩, ⟨.polynomial 18, [3, 37, 34], ⟨123, true, (83483/200000)⟩⟩, ⟨.polynomial 23, [2], ⟨13, true, (452833/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (452833/1000000)⟩, ⟨123, true, (83483/200000)⟩, ⟨19, true, (70023/250000)⟩, ⟨15, true, (452833/1000000)⟩, ⟨56, true, (186151/1000000)⟩, ⟨236, true, (46283/200000)⟩, ⟨169, true, (23523/250000)⟩, ⟨156, true, (86841/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((86299/200000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-452833/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-452833/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-70023/250000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-83483/200000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-163267/500000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-91571/125000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-30369/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, false, (86299/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((86299/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (452833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((452833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (452833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((452833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (70023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((70023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (83483/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((83483/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (163267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((163267/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (91571/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((91571/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨149, true, (30369/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((30369/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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

def terminalBox : Box := [((31/251),(36499/200000)), ((31/251),(200131/500000)), ((601381/1000000),(220/251)), ((23343/55000),(220/251)), ((12178/15625),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((381827/500000),1), ((31/251),(558181/1000000)), ((185987/500000),(549961/1000000)), ((753167/1000000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((601381/1000000),(220/251)), ((23343/55000),(220/251)), ((601381/1000000),(220/251)), ((163501/200000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(558181/1000000)), ((185987/500000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(441093/1000000)⟩, ⟨1,0,false,(359853/1000000)⟩, ⟨1,2,true,(601381/1000000)⟩, ⟨1,5,true,(640147/1000000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨3,4,true,(601381/1000000)⟩, ⟨4,12,true,(185987/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,1,false,(200131/500000)⟩, ⟨6,4,true,(174627/250000)⟩, ⟨6,12,false,(549961/1000000)⟩, ⟨7,4,true,(12178/15625)⟩, ⟨8,10,true,(381827/500000)⟩, ⟨9,13,true,(753167/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  exact coordinate_false p hbox hs hstate46


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBFQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rppmpm
