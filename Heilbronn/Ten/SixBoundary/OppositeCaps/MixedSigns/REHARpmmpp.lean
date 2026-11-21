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

/-! The scalar contradiction of the HA/RE route Rpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,3) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 2, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,1) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (558181/1000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) true (2232030824053/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 6 true
              [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((2232030824053/3451250000000))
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
    cap_seed hs (2,4,6) true (581082018142303/866263750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((581082018142303/866263750000000))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) true (276011681/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((276011681/787512500))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(-1,[125, 69]), (-1,[159, 26]), (1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 3 1 7
def clause : Clause := [[(-1,[13, 257]), (-1,[137, 25]), (-1,[17, 235]), (1,[37, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,7,4,5,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (0,7,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 4 1 9
def clause : Clause := [[(-1,[14, 259]), (-1,[149, 25]), (-1,[19, 245]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.quad (0,2,4,1) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.quad (0,2,5,1) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (-1,[16, 568]), (1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,5,1,8,9⟩
def clause : Clause := [[(1,[125, 289]), (-1,[258, 129]), (-1,[259, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 7 2 4 6 8
def clause : Clause := [[(1,[246, 578]), (-1,[468, 257]), (-1,[268, 457]), (-1,[248, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (-1,[16, 567]), (1,[67, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,5,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C18.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C20.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,4,1) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,2,5,1) [6, 7] true (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 58, 73, 61, 14], ⟨29, true, (131047/1000000)⟩⟩, ⟨.polynomial 1, [69, 59, 68, 62, 15], ⟨39, true, (59597/250000)⟩⟩, ⟨.polynomial 2, [69, 59, 0, 62, 13], ⟨36, true, (5551/50000)⟩⟩, ⟨.polynomial 3, [79, 44, 71, 57, 20], ⟨235, true, (23489/250000)⟩⟩, ⟨.polynomial 4, [69, 44, 64, 48, 22], ⟨146, true, (100951/1000000)⟩⟩, ⟨.polynomial 5, [67, 45, 65, 47, 23], ⟨156, true, (100951/1000000)⟩⟩, ⟨.polynomial 6, [5, 36, 64, 53, 10], ⟨59, true, (39103/250000)⟩⟩, ⟨.polynomial 7, [59, 64, 40, 79, 57, 67, 11], ⟨46, true, (135899/1000000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (135899/1000000)⟩, ⟨59, true, (39103/250000)⟩, ⟨156, true, (100951/1000000)⟩, ⟨146, true, (100951/1000000)⟩, ⟨235, true, (23489/250000)⟩, ⟨36, true, (5551/50000)⟩, ⟨39, true, (59597/250000)⟩, ⟨29, true, (131047/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 65, 38, 80, 55, 68, 12], ⟨56, true, (52907/500000)⟩⟩, ⟨.polynomial 9, [76, 57, 48, 83, 68, 5, 16], ⟨37, true, (93059/1000000)⟩⟩, ⟨.polynomial 10, [75, 58, 69, 63, 74, 59, 32], ⟨147, true, (140699/1000000)⟩⟩, ⟨.polynomial 11, [3, 71, 6], ⟨14, true, (6597/20000)⟩⟩, ⟨.polynomial 12, [3, 72, 6], ⟨15, true, (59953/200000)⟩⟩, ⟨.polynomial 13, [72, 34], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 14, [73, 28], ⟨57, true, (49501/500000)⟩⟩, ⟨.polynomial 15, [74, 26], ⟨79, true, (80399/500000)⟩⟩]
def state1 : List Endpoint := [⟨79, true, (80399/500000)⟩, ⟨57, true, (49501/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨15, true, (59953/200000)⟩, ⟨14, true, (6597/20000)⟩, ⟨147, true, (140699/1000000)⟩, ⟨37, true, (93059/1000000)⟩, ⟨56, true, (52907/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 25], ⟨248, true, (12007/125000)⟩⟩, ⟨.polynomial 17, [4], ⟨13, true, (59953/200000)⟩⟩, ⟨.polynomial 18, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 19, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 20, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [44, 72, 85, 92, 14, 68, 55], ⟨579, true, (15827/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [44, 70, 7, 93, 91, 77, 67], ⟨347, true, (24541/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [45, 71, 8, 94, 86, 6, 58], ⟨478, true, (29627/250000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (29627/250000)⟩, ⟨347, true, (24541/200000)⟩, ⟨579, true, (15827/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨13, true, (59953/200000)⟩, ⟨248, true, (12007/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [44, 1, 88, 14, 11, 66, 61], ⟨157, true, (184211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [43, 65, 85, 22, 6, 4], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, true⟩, [44, 66, 86, 23, 45, 29], ⟨356, false, (752987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 67, 87, 24, 93, 72, 64], ⟨456, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [46, 68, 88, 25, 16, 72], ⟨146, true, (27029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [47, 69, 89, 26, 16, 71], ⟨156, true, (103877/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [46, 1, 90, 22, 45, 31], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [46, 7, 87, 95, 22, 3, 60], ⟨567, true, (130073/1000000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (130073/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨156, true, (103877/1000000)⟩, ⟨146, true, (27029/250000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨157, true, (184211/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨567, true, (130073/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨156, true, (103877/1000000)⟩, ⟨146, true, (27029/250000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨157, true, (184211/1000000)⟩, ⟨579, true, (15827/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨13, true, (59953/200000)⟩, ⟨248, true, (12007/125000)⟩, ⟨79, true, (80399/500000)⟩, ⟨57, true, (49501/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨147, true, (140699/1000000)⟩, ⟨56, true, (52907/500000)⟩, ⟨46, true, (135899/1000000)⟩, ⟨39, true, (59597/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 72, 74, 75, 76, 78, 80, 82, 83, 84, 85, 86, 89, 90, 92, 96, 100, 102, 103, 104, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [29, 37, 60, 62, 11, 19], ⟨36, true, (28869/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [30, 38, 61, 63, 67, 16, 54], ⟨267, true, (26887/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [31, 39, 62, 64, 65, 18, 44], ⟨467, true, (20647/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 5,1, true⟩, [32, 40, 63, 65, 35, 44], ⟨156, false, (178397/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [30, 46, 57, 60, 71, 22, 64], ⟨67, true, (97551/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [29, 5, 3, 59, 17, 50, 48], ⟨478, true, (120361/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [7, 42, 0, 3, 74, 73, 71], ⟨27, true, (119209/1000000)⟩⟩, ⟨.polynomial 21, [71, 28], ⟨39, true, (69801/250000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (69801/250000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨478, true, (120361/1000000)⟩, ⟨67, true, (97551/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨467, true, (20647/200000)⟩, ⟨267, true, (26887/250000)⟩, ⟨36, true, (28869/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [1, 71, 64], ⟨24, true, (305209/1000000)⟩⟩, ⟨.polynomial 23, [2, 23, 63], ⟨25, true, (311211/1000000)⟩⟩, ⟨.polynomial 24, [9, 72, 59], ⟨13, true, (75369/250000)⟩⟩, ⟨.polynomial 25, [29, 73, 14], ⟨14, true, (67403/200000)⟩⟩, ⟨.polynomial 26, [29, 74, 14], ⟨15, true, (302691/1000000)⟩⟩, ⟨.polynomial 27, [75, 8, 52], ⟨17, true, (283551/1000000)⟩⟩, ⟨.polynomial 28, [68, 29, 21], ⟨125, true, (438009/1000000)⟩⟩, ⟨.polynomial 29, [69, 13, 15], ⟨256, true, (330621/1000000)⟩⟩]
def state5 : List Endpoint := [⟨256, true, (330621/1000000)⟩, ⟨125, true, (438009/1000000)⟩, ⟨17, true, (283551/1000000)⟩, ⟨15, true, (302691/1000000)⟩, ⟨14, true, (67403/200000)⟩, ⟨13, true, (75369/250000)⟩, ⟨25, true, (311211/1000000)⟩, ⟨24, true, (305209/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [70, 69, 24], ⟨259, true, (39077/125000)⟩⟩, ⟨.polynomial 31, [14, 11, 53], ⟨468, true, (79149/250000)⟩⟩, ⟨.polynomial 2, [7, 78, 10, 80, 47], ⟨36, true, (124601/1000000)⟩⟩, ⟨.polynomial 4, [7, 68, 81, 71, 52], ⟨146, true, (54563/500000)⟩⟩, ⟨.polynomial 5, [7, 69, 82, 70, 53], ⟨156, true, (104289/1000000)⟩⟩, ⟨.polynomial 32, [9, 62, 82, 68, 53], ⟨149, true, (99699/1000000)⟩⟩, ⟨.polynomial 7, [79, 82, 0, 89, 77, 84, 44], ⟨46, true, (136981/1000000)⟩⟩, ⟨.polynomial 8, [8, 83, 64, 90, 6, 85, 45], ⟨56, true, (136309/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (136309/1000000)⟩, ⟨46, true, (136981/1000000)⟩, ⟨149, true, (99699/1000000)⟩, ⟨156, true, (104289/1000000)⟩, ⟨146, true, (54563/500000)⟩, ⟨36, true, (124601/1000000)⟩, ⟨468, true, (79149/250000)⟩, ⟨259, true, (39077/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [82, 10, 71, 17, 9, 87, 52], ⟨57, true, (461/4000)⟩⟩, ⟨.polynomial 10, [13, 79, 11, 83, 88, 10, 59], ⟨147, true, (85243/500000)⟩⟩, ⟨.polynomial 34, [14, 9, 4, 16, 87, 84, 51], ⟨49, true, (215899/1000000)⟩⟩, ⟨.polynomial 35, [90, 10, 40, 85, 0, 81, 61], ⟨479, true, (108677/1000000)⟩⟩, ⟨.polynomial 11, [5, 90, 8], ⟨14, true, (339107/1000000)⟩⟩, ⟨.polynomial 12, [5, 91, 8], ⟨15, true, (166799/500000)⟩⟩, ⟨.polynomial 36, [39], ⟨124, true, (99/200)⟩⟩, ⟨.polynomial 37, [40], ⟨125, true, (99/200)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (99/200)⟩, ⟨124, true, (99/200)⟩, ⟨15, true, (166799/500000)⟩, ⟨14, true, (339107/1000000)⟩, ⟨479, true, (108677/1000000)⟩, ⟨49, true, (215899/1000000)⟩, ⟨147, true, (85243/500000)⟩, ⟨57, true, (461/4000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨125, true, (99/200)⟩, ⟨124, true, (99/200)⟩, ⟨15, true, (166799/500000)⟩, ⟨14, true, (339107/1000000)⟩, ⟨479, true, (108677/1000000)⟩, ⟨147, true, (85243/500000)⟩, ⟨57, true, (461/4000)⟩, ⟨56, true, (136309/1000000)⟩, ⟨46, true, (136981/1000000)⟩, ⟨36, true, (124601/1000000)⟩, ⟨468, true, (79149/250000)⟩, ⟨259, true, (39077/125000)⟩, ⟨256, true, (330621/1000000)⟩, ⟨17, true, (283551/1000000)⟩, ⟨24, true, (305209/1000000)⟩, ⟨27, true, (119209/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16, 18, 23, 25, 28, 33, 36, 37, 38, 41, 42, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [13, 21], ⟨127, true, (107267/500000)⟩⟩, ⟨.polynomial 15, [14, 31], ⟨79, true, (163421/1000000)⟩⟩, ⟨.polynomial 16, [12, 30], ⟨248, true, (109/1000)⟩⟩, ⟨.polynomial 17, [5], ⟨13, true, (166799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [40, 58, 64, 19, 6, 4, 50], ⟨157, true, (201893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [41, 59, 65, 20, 12, 17, 23], ⟨567, true, (157193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [40, 54, 65, 15, 9, 57], ⟨146, true, (109421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [41, 55, 66, 16, 9, 56], ⟨156, true, (27161/250000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (27161/250000)⟩, ⟨146, true, (109421/1000000)⟩, ⟨567, true, (157193/1000000)⟩, ⟨157, true, (201893/1000000)⟩, ⟨13, true, (166799/500000)⟩, ⟨248, true, (109/1000)⟩, ⟨79, true, (163421/1000000)⟩, ⟨127, true, (107267/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [41, 0, 67, 15, 69, 4], ⟨36, true, (16907/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [39, 47, 66, 68, 24, 8, 61], ⟨267, true, (62351/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [40, 48, 67, 69, 70, 15, 14], ⟨467, true, (11299/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 16, 10, 65, 22, 54, 53], ⟨579, true, (135717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [39, 7, 11, 65, 67, 13], ⟨247, true, (47957/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [39, 7, 3, 66, 10, 57, 23], ⟨478, true, (64521/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [39, 2, 66, 67, 77, 21, 71], ⟨67, true, (98349/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [32, 52, 1, 4, 29, 78, 77], ⟨27, true, (61451/500000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (61451/500000)⟩, ⟨67, true, (98349/1000000)⟩, ⟨478, true, (64521/500000)⟩, ⟨247, true, (47957/500000)⟩, ⟨579, true, (135717/1000000)⟩, ⟨467, true, (11299/100000)⟩, ⟨267, true, (62351/500000)⟩, ⟨36, true, (16907/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [0, 22, 69], ⟨25, true, (20697/62500)⟩⟩, ⟨.polynomial 25, [25, 76, 10], ⟨14, true, (169701/500000)⟩⟩, ⟨.polynomial 26, [25, 77, 10], ⟨15, true, (337953/1000000)⟩⟩, ⟨.polynomial 27, [78, 4, 59], ⟨17, true, (284349/1000000)⟩⟩, ⟨.polynomial 38, [7, 72, 24], ⟨249, true, (297591/1000000)⟩⟩, ⟨.polynomial 28, [74, 20, 16], ⟨125, true, (509427/1000000)⟩⟩, ⟨.polynomial 29, [75, 12, 16], ⟨256, true, (74979/200000)⟩⟩, ⟨.polynomial 30, [76, 75, 11], ⟨259, true, (321717/1000000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (321717/1000000)⟩, ⟨256, true, (74979/200000)⟩, ⟨125, true, (509427/1000000)⟩, ⟨249, true, (297591/1000000)⟩, ⟨17, true, (284349/1000000)⟩, ⟨15, true, (337953/1000000)⟩, ⟨14, true, (169701/500000)⟩, ⟨25, true, (20697/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [13, 10, 61], ⟨468, true, (41879/125000)⟩⟩, ⟨.polynomial 39, [19, 66, 62], ⟨568, true, (343193/1000000)⟩⟩, ⟨.polynomial 4, [8, 74, 85, 77, 60], ⟨146, true, (54731/500000)⟩⟩, ⟨.polynomial 5, [8, 75, 86, 76, 61], ⟨156, true, (54629/500000)⟩⟩, ⟨.polynomial 32, [10, 70, 86, 74, 61], ⟨149, true, (20007/200000)⟩⟩, ⟨.polynomial 40, [36, 68, 88, 3, 45], ⟨68, true, (15623/125000)⟩⟩, ⟨.polynomial 7, [31, 87, 1, 93, 9, 89, 54], ⟨46, true, (72113/500000)⟩⟩, ⟨.polynomial 8, [9, 88, 73, 94, 7, 90, 63], ⟨129, true, (122609/500000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (122609/500000)⟩, ⟨46, true, (72113/500000)⟩, ⟨68, true, (15623/125000)⟩, ⟨149, true, (20007/200000)⟩, ⟨156, true, (54629/500000)⟩, ⟨146, true, (54731/500000)⟩, ⟨568, true, (343193/1000000)⟩, ⟨468, true, (41879/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [10, 89, 74, 95, 8, 91, 56], ⟨56, true, (149319/1000000)⟩⟩, ⟨.polynomial 33, [88, 13, 79, 17, 11, 93, 62], ⟨57, true, (61747/500000)⟩⟩, ⟨.polynomial 10, [16, 87, 14, 89, 94, 12, 69], ⟨147, true, (180619/1000000)⟩⟩, ⟨.polynomial 34, [17, 11, 6, 18, 93, 90, 62], ⟨49, true, (222969/1000000)⟩⟩, ⟨.polynomial 35, [96, 12, 34, 91, 0, 89, 71], ⟨479, true, (111467/1000000)⟩⟩, ⟨.polynomial 41, [21, 3, 90], ⟨25, true, (84849/250000)⟩⟩, ⟨.polynomial 11, [7, 97, 11], ⟨14, true, (5417/15625)⟩⟩, ⟨.polynomial 12, [6, 98, 11], ⟨15, true, (351577/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (351577/1000000)⟩, ⟨14, true, (5417/15625)⟩, ⟨25, true, (84849/250000)⟩, ⟨479, true, (111467/1000000)⟩, ⟨49, true, (222969/1000000)⟩, ⟨147, true, (180619/1000000)⟩, ⟨57, true, (61747/500000)⟩, ⟨56, true, (149319/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨15, true, (351577/1000000)⟩, ⟨14, true, (5417/15625)⟩, ⟨25, true, (84849/250000)⟩, ⟨479, true, (111467/1000000)⟩, ⟨147, true, (180619/1000000)⟩, ⟨57, true, (61747/500000)⟩, ⟨56, true, (149319/1000000)⟩, ⟨129, true, (122609/500000)⟩, ⟨46, true, (72113/500000)⟩, ⟨68, true, (15623/125000)⟩, ⟨568, true, (343193/1000000)⟩, ⟨468, true, (41879/125000)⟩, ⟨259, true, (321717/1000000)⟩, ⟨256, true, (74979/200000)⟩, ⟨125, true, (509427/1000000)⟩, ⟨17, true, (284349/1000000)⟩, ⟨27, true, (61451/500000)⟩, ⟨247, true, (47957/500000)⟩, ⟨36, true, (16907/125000)⟩, ⟨124, true, (99/200)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 24, 27, 31, 41, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [61, 9, 42], ⟨18, true, (38873/125000)⟩⟩, ⟨.polynomial 13, [16, 25], ⟨127, true, (215137/1000000)⟩⟩, ⟨.polynomial 43, [1, 26], ⟨128, true, (235289/1000000)⟩⟩, ⟨.polynomial 15, [18, 36], ⟨79, true, (163881/1000000)⟩⟩, ⟨.polynomial 16, [15, 35], ⟨248, true, (28837/250000)⟩⟩, ⟨.polynomial 44, [15, 34], ⟨258, true, (126229/1000000)⟩⟩, ⟨.polynomial 17, [6], ⟨13, true, (351577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [46, 24, 69, 23, 7, 21, 56], ⟨157, true, (25903/125000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (25903/125000)⟩, ⟨13, true, (351577/1000000)⟩, ⟨258, true, (126229/1000000)⟩, ⟨248, true, (28837/250000)⟩, ⟨79, true, (163881/1000000)⟩, ⟨128, true, (235289/1000000)⟩, ⟨127, true, (215137/1000000)⟩, ⟨18, true, (38873/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [47, 25, 70, 24, 14, 21, 29], ⟨567, true, (164999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [46, 60, 70, 27, 10, 63], ⟨146, true, (110489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [47, 61, 71, 28, 10, 62], ⟨156, true, (55589/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [47, 0, 72, 17, 74, 4], ⟨36, true, (1459/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [48, 1, 73, 18, 76, 6, 9], ⟨268, true, (64937/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [49, 2, 74, 19, 47, 39], ⟨568, false, (741637/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [47, 55, 73, 75, 30, 12, 69], ⟨267, true, (15703/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [48, 56, 74, 76, 77, 19, 18], ⟨467, true, (115763/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (115763/1000000)⟩, ⟨267, true, (15703/125000)⟩, ⟨568, false, (741637/1000000)⟩, ⟨268, true, (64937/500000)⟩, ⟨36, true, (1459/10000)⟩, ⟨156, true, (55589/500000)⟩, ⟨146, true, (110489/1000000)⟩, ⟨567, true, (164999/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 20, 14, 33, 28, 62, 61], ⟨579, true, (140131/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [47, 9, 15, 73, 74, 36], ⟨247, true, (9603/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [47, 9, 3, 74, 13, 65, 29], ⟨478, true, (26701/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [47, 2, 74, 75, 84, 25, 78], ⟨67, true, (19991/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [6, 60, 64, 11, 22, 85, 84], ⟨27, true, (123897/1000000)⟩⟩, ⟨.polynomial 23, [0, 26, 77], ⟨25, true, (340391/1000000)⟩⟩, ⟨.polynomial 25, [30, 83, 12], ⟨14, true, (69543/200000)⟩⟩, ⟨.polynomial 26, [29, 84, 12], ⟨15, true, (353497/1000000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (353497/1000000)⟩, ⟨14, true, (69543/200000)⟩, ⟨25, true, (340391/1000000)⟩, ⟨27, true, (123897/1000000)⟩, ⟨67, true, (19991/200000)⟩, ⟨478, true, (26701/200000)⟩, ⟨247, true, (9603/100000)⟩, ⟨579, true, (140131/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [85, 4, 67], ⟨17, true, (57191/200000)⟩⟩, ⟨.polynomial 38, [7, 80, 28], ⟨249, true, (300497/1000000)⟩⟩, ⟨.polynomial 28, [82, 24, 18], ⟨125, true, (515361/1000000)⟩⟩, ⟨.polynomial 29, [83, 12, 18], ⟨256, true, (383623/1000000)⟩⟩, ⟨.polynomial 30, [84, 83, 11], ⟨259, true, (326131/1000000)⟩⟩, ⟨.polynomial 31, [13, 10, 69], ⟨468, true, (85567/250000)⟩⟩, ⟨.polynomial 39, [21, 74, 70], ⟨568, true, (350999/1000000)⟩⟩, ⟨.polynomial 45, [25, 38, 2, 28, 61], ⟨289, true, (128303/1000000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (128303/1000000)⟩, ⟨568, true, (350999/1000000)⟩, ⟨468, true, (85567/250000)⟩, ⟨259, true, (326131/1000000)⟩, ⟨256, true, (383623/1000000)⟩, ⟨125, true, (515361/1000000)⟩, ⟨249, true, (300497/1000000)⟩, ⟨17, true, (57191/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨289, true, (128303/1000000)⟩, ⟨568, true, (350999/1000000)⟩, ⟨468, true, (85567/250000)⟩, ⟨259, true, (326131/1000000)⟩, ⟨256, true, (383623/1000000)⟩, ⟨125, true, (515361/1000000)⟩, ⟨249, true, (300497/1000000)⟩, ⟨17, true, (57191/200000)⟩, ⟨15, true, (353497/1000000)⟩, ⟨14, true, (69543/200000)⟩, ⟨25, true, (340391/1000000)⟩, ⟨27, true, (123897/1000000)⟩, ⟨247, true, (9603/100000)⟩, ⟨268, true, (64937/500000)⟩, ⟨36, true, (1459/10000)⟩, ⟨567, true, (164999/1000000)⟩, ⟨248, true, (28837/250000)⟩, ⟨79, true, (163881/1000000)⟩, ⟨56, true, (149319/1000000)⟩, ⟨124, true, (99/200)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 19, 20, 23, 27, 28, 38, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [9, 50, 60, 53, 37], ⟨146, true, (55317/500000)⟩⟩, ⟨.polynomial 5, [9, 51, 61, 52, 38], ⟨156, true, (13931/125000)⟩⟩, ⟨.polynomial 32, [11, 46, 61, 50, 38], ⟨149, true, (101207/1000000)⟩⟩, ⟨.polynomial 40, [21, 45, 63, 4, 23], ⟨68, true, (13041/100000)⟩⟩, ⟨.polynomial 7, [23, 62, 1, 68, 10, 64, 31], ⟨46, true, (28977/200000)⟩⟩, ⟨.polynomial 8, [10, 63, 49, 69, 8, 65, 40], ⟨129, true, (247963/1000000)⟩⟩, ⟨.polynomial 8, [11, 64, 50, 70, 9, 66, 33], ⟨56, true, (150991/1000000)⟩⟩, ⟨.polynomial 33, [63, 14, 55, 18, 12, 68, 39], ⟨57, true, (62279/500000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (62279/500000)⟩, ⟨56, true, (150991/1000000)⟩, ⟨129, true, (247963/1000000)⟩, ⟨46, true, (28977/200000)⟩, ⟨68, true, (13041/100000)⟩, ⟨149, true, (101207/1000000)⟩, ⟨156, true, (13931/125000)⟩, ⟨146, true, (55317/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [17, 63, 15, 64, 69, 13, 46], ⟨147, true, (182913/1000000)⟩⟩, ⟨.polynomial 34, [18, 12, 6, 19, 68, 65, 39], ⟨49, true, (229561/1000000)⟩⟩, ⟨.polynomial 35, [71, 13, 27, 66, 0, 65, 48], ⟨479, true, (56529/500000)⟩⟩, ⟨.polynomial 46, [13, 66, 24, 58, 27, 26, 42], ⟨578, true, (93831/1000000)⟩⟩, ⟨.polynomial 41, [23, 4, 67], ⟨25, true, (68291/200000)⟩⟩, ⟨.polynomial 11, [8, 73, 12], ⟨14, true, (348519/1000000)⟩⟩, ⟨.polynomial 12, [7, 74, 12], ⟨15, true, (355439/1000000)⟩⟩, ⟨.polynomial 42, [75, 11, 57], ⟨18, true, (31641/100000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (31641/100000)⟩, ⟨15, true, (355439/1000000)⟩, ⟨14, true, (348519/1000000)⟩, ⟨25, true, (68291/200000)⟩, ⟨578, true, (93831/1000000)⟩, ⟨479, true, (56529/500000)⟩, ⟨49, true, (229561/1000000)⟩, ⟨147, true, (182913/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [31, 4, 56], ⟨568, true, (35183/100000)⟩⟩, ⟨.polynomial 13, [24, 41], ⟨127, true, (216353/1000000)⟩⟩, ⟨.polynomial 43, [2, 42], ⟨128, true, (47879/200000)⟩⟩, ⟨.polynomial 15, [26, 52], ⟨79, true, (82403/500000)⟩⟩, ⟨.polynomial 16, [22, 51], ⟨248, true, (117839/1000000)⟩⟩, ⟨.polynomial 44, [4, 50], ⟨258, true, (64703/500000)⟩⟩, ⟨.polynomial 17, [7], ⟨13, true, (355439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [62, 35, 84, 34, 8, 28, 71], ⟨157, true, (1043/5000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (1043/5000)⟩, ⟨13, true, (355439/1000000)⟩, ⟨258, true, (64703/500000)⟩, ⟨248, true, (117839/1000000)⟩, ⟨79, true, (82403/500000)⟩, ⟨128, true, (47879/200000)⟩, ⟨127, true, (216353/1000000)⟩, ⟨568, true, (35183/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [63, 36, 85, 35, 17, 28, 45], ⟨567, true, (166411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [62, 75, 85, 39, 11, 78], ⟨146, true, (110747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [63, 76, 86, 40, 11, 77], ⟨156, true, (55861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [63, 0, 87, 20, 89, 4], ⟨36, true, (73837/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [64, 1, 88, 21, 62, 54], ⟨568, false, (74151/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [62, 70, 87, 89, 40, 11, 83], ⟨267, true, (63049/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [63, 71, 88, 90, 93, 11, 30], ⟨268, true, (32997/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [64, 72, 89, 91, 92, 22, 20], ⟨467, true, (116597/1000000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (116597/1000000)⟩, ⟨268, true, (32997/250000)⟩, ⟨267, true, (63049/500000)⟩, ⟨568, false, (74151/100000)⟩, ⟨36, true, (73837/500000)⟩, ⟨156, true, (55861/500000)⟩, ⟨146, true, (110747/1000000)⟩, ⟨567, true, (166411/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 23, 14, 44, 35, 77, 76], ⟨579, true, (141651/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [63, 9, 15, 88, 89, 52], ⟨247, true, (96263/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [63, 9, 4, 89, 13, 80, 36], ⟨478, true, (33809/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [63, 2, 89, 90, 99, 28, 93], ⟨67, true, (50081/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [7, 76, 24, 11, 23, 100, 99], ⟨27, true, (124161/1000000)⟩⟩, ⟨.polynomial 23, [0, 29, 92], ⟨25, true, (341719/1000000)⟩⟩, ⟨.polynomial 25, [33, 98, 12], ⟨14, true, (43579/125000)⟩⟩, ⟨.polynomial 26, [32, 99, 12], ⟨15, true, (355713/1000000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (355713/1000000)⟩, ⟨14, true, (43579/125000)⟩, ⟨25, true, (341719/1000000)⟩, ⟨27, true, (124161/1000000)⟩, ⟨67, true, (50081/500000)⟩, ⟨478, true, (33809/250000)⟩, ⟨247, true, (96263/1000000)⟩, ⟨579, true, (141651/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨15, true, (355713/1000000)⟩, ⟨14, true, (43579/125000)⟩, ⟨25, true, (341719/1000000)⟩, ⟨27, true, (124161/1000000)⟩, ⟨67, true, (50081/500000)⟩, ⟨478, true, (33809/250000)⟩, ⟨247, true, (96263/1000000)⟩, ⟨579, true, (141651/1000000)⟩, ⟨467, true, (116597/1000000)⟩, ⟨268, true, (32997/250000)⟩, ⟨267, true, (63049/500000)⟩, ⟨36, true, (73837/500000)⟩, ⟨567, true, (166411/1000000)⟩, ⟨157, true, (1043/5000)⟩, ⟨258, true, (64703/500000)⟩, ⟨248, true, (117839/1000000)⟩, ⟨79, true, (82403/500000)⟩, ⟨128, true, (47879/200000)⟩, ⟨127, true, (216353/1000000)⟩, ⟨578, true, (93831/1000000)⟩, ⟨479, true, (56529/500000)⟩, ⟨147, true, (182913/1000000)⟩, ⟨56, true, (150991/1000000)⟩, ⟨129, true, (247963/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 19, 20, 21, 22, 28, 29, 31, 33, 34, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [64, 4, 47], ⟨17, true, (143081/500000)⟩⟩, ⟨.polynomial 48, [7, 19, 22], ⟨124, true, (495529/1000000)⟩⟩, ⟨.polynomial 38, [8, 60, 22], ⟨249, true, (302321/1000000)⟩⟩, ⟨.polynomial 28, [62, 21, 16], ⟨125, true, (517953/1000000)⟩⟩, ⟨.polynomial 29, [63, 14, 16], ⟨256, true, (385509/1000000)⟩⟩, ⟨.polynomial 30, [64, 63, 12], ⟨259, true, (327651/1000000)⟩⟩, ⟨.polynomial 31, [14, 11, 50], ⟨468, true, (344833/1000000)⟩⟩, ⟨.polynomial 39, [19, 26, 51], ⟨568, true, (176621/500000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (176621/500000)⟩, ⟨468, true, (344833/1000000)⟩, ⟨259, true, (327651/1000000)⟩, ⟨256, true, (385509/1000000)⟩, ⟨125, true, (517953/1000000)⟩, ⟨249, true, (302321/1000000)⟩, ⟨124, true, (495529/1000000)⟩, ⟨17, true, (143081/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [68, 26, 6, 67, 42], ⟨247, true, (96321/1000000)⟩⟩, ⟨.polynomial 45, [23, 32, 3, 26, 43], ⟨289, true, (131683/1000000)⟩⟩, ⟨.polynomial 4, [11, 64, 74, 67, 51], ⟨146, true, (110763/1000000)⟩⟩, ⟨.polynomial 5, [11, 65, 75, 66, 52], ⟨156, true, (111761/1000000)⟩⟩, ⟨.polynomial 32, [13, 60, 75, 64, 52], ⟨149, true, (12667/125000)⟩⟩, ⟨.polynomial 40, [35, 59, 77, 5, 37], ⟨68, true, (13143/100000)⟩⟩, ⟨.polynomial 7, [12, 76, 1, 82, 11, 78, 45], ⟨46, true, (72643/500000)⟩⟩, ⟨.polynomial 8, [11, 77, 63, 83, 9, 79, 54], ⟨129, true, (49811/200000)⟩⟩]
def state23 : List Endpoint := [⟨129, true, (49811/200000)⟩, ⟨46, true, (72643/500000)⟩, ⟨68, true, (13143/100000)⟩, ⟨149, true, (12667/125000)⟩, ⟨156, true, (111761/1000000)⟩, ⟨146, true, (110763/1000000)⟩, ⟨289, true, (131683/1000000)⟩, ⟨247, true, (96321/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [12, 78, 64, 84, 10, 80, 47], ⟨56, true, (30331/200000)⟩⟩, ⟨.polynomial 33, [77, 16, 69, 20, 13, 82, 53], ⟨57, true, (124909/1000000)⟩⟩, ⟨.polynomial 10, [19, 77, 17, 78, 83, 14, 60], ⟨147, true, (36687/200000)⟩⟩, ⟨.polynomial 34, [20, 13, 6, 21, 82, 79, 53], ⟨49, true, (230761/1000000)⟩⟩, ⟨.polynomial 35, [85, 14, 36, 80, 0, 79, 62], ⟨479, true, (2841/25000)⟩⟩, ⟨.polynomial 46, [14, 80, 30, 72, 36, 33, 56], ⟨578, true, (95341/1000000)⟩⟩, ⟨.polynomial 41, [25, 4, 81], ⟨25, true, (34207/100000)⟩⟩, ⟨.polynomial 11, [8, 87, 12], ⟨14, true, (349049/1000000)⟩⟩]
def state24 : List Endpoint := [⟨14, true, (349049/1000000)⟩, ⟨25, true, (34207/100000)⟩, ⟨578, true, (95341/1000000)⟩, ⟨479, true, (2841/25000)⟩, ⟨49, true, (230761/1000000)⟩, ⟨147, true, (36687/200000)⟩, ⟨57, true, (124909/1000000)⟩, ⟨56, true, (30331/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [7, 88, 12], ⟨15, true, (5569/15625)⟩⟩, ⟨.polynomial 42, [89, 11, 71], ⟨18, true, (31743/100000)⟩⟩, ⟨.polynomial 50, [17, 44, 7], ⟨124, true, (496109/1000000)⟩⟩, ⟨.polynomial 47, [39, 5, 71], ⟨568, true, (5543/15625)⟩⟩, ⟨.polynomial 13, [27, 56], ⟨127, true, (216509/1000000)⟩⟩, ⟨.polynomial 43, [3, 57], ⟨128, true, (120083/500000)⟩⟩, ⟨.polynomial 15, [29, 67], ⟨79, true, (82463/500000)⟩⟩, ⟨.polynomial 16, [24, 66], ⟨248, true, (59361/500000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (59361/500000)⟩, ⟨79, true, (82463/500000)⟩, ⟨128, true, (120083/500000)⟩, ⟨127, true, (216509/1000000)⟩, ⟨568, true, (5543/15625)⟩, ⟨124, true, (496109/1000000)⟩, ⟨18, true, (31743/100000)⟩, ⟨15, true, (5569/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨248, true, (59361/500000)⟩, ⟨79, true, (82463/500000)⟩, ⟨128, true, (120083/500000)⟩, ⟨127, true, (216509/1000000)⟩, ⟨568, true, (5543/15625)⟩, ⟨124, true, (496109/1000000)⟩, ⟨15, true, (5569/15625)⟩, ⟨14, true, (349049/1000000)⟩, ⟨25, true, (34207/100000)⟩, ⟨578, true, (95341/1000000)⟩, ⟨479, true, (2841/25000)⟩, ⟨147, true, (36687/200000)⟩, ⟨57, true, (124909/1000000)⟩, ⟨56, true, (30331/200000)⟩, ⟨129, true, (49811/200000)⟩, ⟨46, true, (72643/500000)⟩, ⟨289, true, (131683/1000000)⟩, ⟨247, true, (96321/1000000)⟩, ⟨468, true, (344833/1000000)⟩, ⟨259, true, (327651/1000000)⟩, ⟨256, true, (385509/1000000)⟩, ⟨125, true, (517953/1000000)⟩, ⟨27, true, (124161/1000000)⟩, ⟨36, true, (73837/500000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 22, 23, 25, 26, 27, 28, 35, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 44, [4, 33], ⟨258, true, (130481/1000000)⟩⟩, ⟨.polynomial 17, [7], ⟨13, true, (5569/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [45, 19, 67, 24, 8, 23, 54], ⟨157, true, (209183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [46, 20, 68, 25, 16, 23, 28], ⟨567, true, (10423/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [45, 58, 68, 27, 11, 61], ⟨146, true, (55411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [46, 59, 69, 28, 11, 60], ⟨156, true, (5593/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [46, 0, 70, 19, 72, 4], ⟨36, true, (4633/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [47, 1, 71, 20, 45, 37], ⟨568, false, (37073/50000)⟩⟩]
def state26 : List Endpoint := [⟨568, false, (37073/50000)⟩, ⟨36, true, (4633/31250)⟩, ⟨156, true, (5593/50000)⟩, ⟨146, true, (55411/500000)⟩, ⟨567, true, (10423/62500)⟩, ⟨157, true, (209183/1000000)⟩, ⟨13, true, (5569/15625)⟩, ⟨258, true, (130481/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [45, 53, 70, 72, 30, 11, 66], ⟨267, true, (31547/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [46, 54, 71, 73, 76, 11, 25], ⟨268, true, (132879/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [47, 55, 72, 74, 75, 21, 20], ⟨467, true, (58417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 22, 14, 28, 30, 60, 59], ⟨579, true, (35527/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [46, 9, 15, 71, 72, 17], ⟨247, true, (19283/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [46, 9, 4, 72, 13, 63, 31], ⟨478, true, (67923/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [46, 2, 72, 73, 82, 27, 76], ⟨67, true, (25061/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [7, 59, 24, 11, 23, 83, 82], ⟨27, true, (1553/12500)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (1553/12500)⟩, ⟨67, true, (25061/250000)⟩, ⟨478, true, (67923/500000)⟩, ⟨247, true, (19283/200000)⟩, ⟨579, true, (35527/250000)⟩, ⟨467, true, (58417/500000)⟩, ⟨268, true, (132879/1000000)⟩, ⟨267, true, (31547/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [0, 28, 75], ⟨25, true, (342149/1000000)⟩⟩, ⟨.polynomial 25, [32, 81, 12], ⟨14, true, (87277/250000)⟩⟩, ⟨.polynomial 26, [31, 82, 12], ⟨15, true, (71303/200000)⟩⟩, ⟨.polynomial 27, [83, 4, 66], ⟨17, true, (71561/250000)⟩⟩, ⟨.polynomial 48, [7, 23, 31], ⟨124, true, (496359/1000000)⟩⟩, ⟨.polynomial 38, [8, 79, 31], ⟨249, true, (60611/200000)⟩⟩, ⟨.polynomial 28, [81, 25, 19], ⟨125, true, (129673/250000)⟩⟩, ⟨.polynomial 29, [82, 14, 19], ⟨256, true, (96489/250000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (96489/250000)⟩, ⟨125, true, (129673/250000)⟩, ⟨249, true, (60611/200000)⟩, ⟨124, true, (496359/1000000)⟩, ⟨17, true, (71561/250000)⟩, ⟨15, true, (71303/200000)⟩, ⟨14, true, (87277/250000)⟩, ⟨25, true, (342149/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [83, 82, 12], ⟨259, true, (82027/250000)⟩⟩, ⟨.polynomial 31, [14, 11, 69], ⟨468, true, (4321/12500)⟩⟩, ⟨.polynomial 39, [22, 35, 70], ⟨568, true, (355109/1000000)⟩⟩, ⟨.polynomial 49, [87, 30, 6, 86, 61], ⟨247, true, (96443/1000000)⟩⟩, ⟨.polynomial 45, [27, 42, 3, 30, 62], ⟨289, true, (66301/500000)⟩⟩, ⟨.polynomial 4, [11, 83, 93, 86, 70], ⟨146, true, (11083/100000)⟩⟩, ⟨.polynomial 5, [11, 84, 94, 85, 71], ⟨156, true, (55937/500000)⟩⟩, ⟨.polynomial 32, [13, 79, 94, 83, 71], ⟨149, true, (101403/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (101403/1000000)⟩, ⟨156, true, (55937/500000)⟩, ⟨146, true, (11083/100000)⟩, ⟨289, true, (66301/500000)⟩, ⟨247, true, (96443/1000000)⟩, ⟨568, true, (355109/1000000)⟩, ⟨468, true, (4321/12500)⟩, ⟨259, true, (82027/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨149, true, (101403/1000000)⟩, ⟨156, true, (55937/500000)⟩, ⟨146, true, (11083/100000)⟩, ⟨289, true, (66301/500000)⟩, ⟨247, true, (96443/1000000)⟩, ⟨568, true, (355109/1000000)⟩, ⟨468, true, (4321/12500)⟩, ⟨259, true, (82027/250000)⟩, ⟨256, true, (96489/250000)⟩, ⟨125, true, (129673/250000)⟩, ⟨249, true, (60611/200000)⟩, ⟨124, true, (496359/1000000)⟩, ⟨17, true, (71561/250000)⟩, ⟨14, true, (87277/250000)⟩, ⟨25, true, (342149/1000000)⟩, ⟨27, true, (1553/12500)⟩, ⟨268, true, (132879/1000000)⟩, ⟨36, true, (4633/31250)⟩, ⟨567, true, (10423/62500)⟩, ⟨248, true, (59361/500000)⟩, ⟨79, true, (82463/500000)⟩, ⟨127, true, (216509/1000000)⟩, ⟨56, true, (30331/200000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 22, 25, 28, 32, 33, 35, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [22, 45, 63, 5, 23], ⟨68, true, (13209/100000)⟩⟩, ⟨.polynomial 7, [12, 62, 1, 68, 11, 64, 31], ⟨46, true, (2911/20000)⟩⟩, ⟨.polynomial 8, [11, 63, 49, 69, 9, 65, 40], ⟨129, true, (62343/250000)⟩⟩, ⟨.polynomial 8, [12, 64, 50, 70, 10, 66, 33], ⟨56, true, (18981/125000)⟩⟩, ⟨.polynomial 33, [63, 16, 55, 19, 13, 68, 39], ⟨57, true, (125013/1000000)⟩⟩, ⟨.polynomial 10, [18, 63, 17, 64, 69, 14, 46], ⟨147, true, (183617/1000000)⟩⟩, ⟨.polynomial 34, [19, 13, 6, 20, 68, 65, 39], ⟨49, true, (14451/62500)⟩⟩, ⟨.polynomial 35, [71, 14, 27, 66, 0, 65, 48], ⟨479, true, (113791/1000000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (113791/1000000)⟩, ⟨49, true, (14451/62500)⟩, ⟨147, true, (183617/1000000)⟩, ⟨57, true, (125013/1000000)⟩, ⟨56, true, (18981/125000)⟩, ⟨129, true, (62343/250000)⟩, ⟨46, true, (2911/20000)⟩, ⟨68, true, (13209/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [14, 66, 24, 58, 27, 26, 42], ⟨578, true, (11983/125000)⟩⟩, ⟨.polynomial 41, [24, 4, 67], ⟨25, true, (342253/1000000)⟩⟩, ⟨.polynomial 11, [8, 73, 12], ⟨14, true, (17469/50000)⟩⟩, ⟨.polynomial 12, [7, 74, 12], ⟨15, true, (178361/500000)⟩⟩, ⟨.polynomial 42, [75, 11, 57], ⟨18, true, (31809/100000)⟩⟩, ⟨.polynomial 50, [17, 34, 7], ⟨124, true, (496569/1000000)⟩⟩, ⟨.polynomial 47, [32, 5, 57], ⟨568, true, (22227/62500)⟩⟩, ⟨.polynomial 13, [27, 42], ⟨127, true, (216571/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (216571/1000000)⟩, ⟨568, true, (22227/62500)⟩, ⟨124, true, (496569/1000000)⟩, ⟨18, true, (31809/100000)⟩, ⟨15, true, (178361/500000)⟩, ⟨14, true, (17469/50000)⟩, ⟨25, true, (342253/1000000)⟩, ⟨578, true, (11983/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [3, 43], ⟨128, true, (120333/500000)⟩⟩, ⟨.polynomial 15, [29, 53], ⟨79, true, (164973/1000000)⟩⟩, ⟨.polynomial 16, [24, 52], ⟨248, true, (59507/500000)⟩⟩, ⟨.polynomial 44, [4, 51], ⟨258, true, (32701/250000)⟩⟩, ⟨.polynomial 17, [8], ⟨13, true, (178361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [63, 25, 85, 36, 9, 30, 72], ⟨157, true, (209367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [64, 26, 86, 37, 18, 30, 46], ⟨567, true, (166859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [63, 76, 86, 40, 12, 79], ⟨146, true, (27717/250000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (27717/250000)⟩, ⟨567, true, (166859/1000000)⟩, ⟨157, true, (209367/1000000)⟩, ⟨13, true, (178361/500000)⟩, ⟨258, true, (32701/250000)⟩, ⟨248, true, (59507/500000)⟩, ⟨79, true, (164973/1000000)⟩, ⟨128, true, (120333/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [64, 77, 87, 41, 12, 78], ⟨156, true, (111903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [64, 0, 88, 21, 90, 4], ⟨36, true, (148431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [65, 1, 89, 22, 63, 55], ⟨568, false, (148289/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [63, 71, 88, 90, 42, 11, 84], ⟨267, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [64, 72, 89, 91, 94, 11, 31], ⟨268, true, (133183/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [65, 73, 90, 92, 93, 23, 21], ⟨467, true, (23381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 24, 14, 34, 37, 78, 77], ⟨579, true, (35563/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [64, 9, 15, 89, 90, 17], ⟨247, true, (48239/500000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (48239/500000)⟩, ⟨579, true, (35563/250000)⟩, ⟨467, true, (23381/200000)⟩, ⟨268, true, (133183/1000000)⟩, ⟨267, true, (126219/1000000)⟩, ⟨568, false, (148289/200000)⟩, ⟨36, true, (148431/1000000)⟩, ⟨156, true, (111903/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 0,6, false⟩, [64, 9, 4, 90, 58, 70], ⟨67, false, (5297/20000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [65, 10, 5, 91, 14, 82, 39], ⟨478, true, (136047/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [65, 3, 91, 92, 101, 30, 95], ⟨67, true, (25067/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [8, 78, 26, 12, 25, 102, 101], ⟨27, true, (124263/1000000)⟩⟩, ⟨.polynomial 23, [0, 31, 94], ⟨25, true, (85569/250000)⟩⟩, ⟨.polynomial 25, [35, 100, 13], ⟨14, true, (174709/500000)⟩⟩, ⟨.polynomial 27, [101, 3, 84], ⟨17, true, (71567/250000)⟩⟩, ⟨.polynomial 48, [7, 23, 33], ⟨124, true, (248333/500000)⟩⟩]
def state34 : List Endpoint := [⟨124, true, (248333/500000)⟩, ⟨17, true, (71567/250000)⟩, ⟨14, true, (174709/500000)⟩, ⟨25, true, (85569/250000)⟩, ⟨27, true, (124263/1000000)⟩, ⟨67, true, (25067/250000)⟩, ⟨478, true, (136047/1000000)⟩, ⟨67, false, (5297/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨124, true, (248333/500000)⟩, ⟨17, true, (71567/250000)⟩, ⟨14, true, (174709/500000)⟩, ⟨25, true, (85569/250000)⟩, ⟨27, true, (124263/1000000)⟩, ⟨478, true, (136047/1000000)⟩, ⟨67, false, (5297/20000)⟩, ⟨247, true, (48239/500000)⟩, ⟨579, true, (35563/250000)⟩, ⟨467, true, (23381/200000)⟩, ⟨268, true, (133183/1000000)⟩, ⟨267, true, (126219/1000000)⟩, ⟨36, true, (148431/1000000)⟩, ⟨567, true, (166859/1000000)⟩, ⟨157, true, (209367/1000000)⟩, ⟨258, true, (32701/250000)⟩, ⟨248, true, (59507/500000)⟩, ⟨79, true, (164973/1000000)⟩, ⟨128, true, (120333/500000)⟩, ⟨127, true, (216571/1000000)⟩, ⟨578, true, (11983/125000)⟩, ⟨479, true, (113791/1000000)⟩, ⟨56, true, (18981/125000)⟩, ⟨129, true, (62343/250000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 24, 31, 32, 36, 37, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 38, [7, 58, 21], ⟨249, true, (303269/1000000)⟩⟩, ⟨.polynomial 28, [60, 20, 15], ⟨125, true, (259469/500000)⟩⟩, ⟨.polynomial 29, [61, 13, 15], ⟨256, true, (193039/500000)⟩⟩, ⟨.polynomial 30, [62, 61, 11], ⟨259, true, (82063/250000)⟩⟩, ⟨.polynomial 31, [13, 9, 48], ⟨468, true, (10811/31250)⟩⟩, ⟨.polynomial 39, [18, 25, 49], ⟨568, true, (355723/1000000)⟩⟩, ⟨.polynomial 49, [66, 25, 6, 65, 40], ⟨247, true, (96489/1000000)⟩⟩, ⟨.polynomial 45, [22, 30, 3, 25, 41], ⟨289, true, (16623/125000)⟩⟩]
def state35 : List Endpoint := [⟨289, true, (16623/125000)⟩, ⟨247, true, (96489/1000000)⟩, ⟨568, true, (355723/1000000)⟩, ⟨468, true, (10811/31250)⟩, ⟨259, true, (82063/250000)⟩, ⟨256, true, (193039/500000)⟩, ⟨125, true, (259469/500000)⟩, ⟨249, true, (303269/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [10, 62, 72, 65, 49], ⟨146, true, (55437/500000)⟩⟩, ⟨.polynomial 32, [11, 57, 72, 61, 49], ⟨149, true, (101447/1000000)⟩⟩, ⟨.polynomial 51, [32, 57, 74, 23, 16], ⟨156, true, (111911/1000000)⟩⟩, ⟨.polynomial 40, [33, 57, 75, 5, 35], ⟨68, true, (1323/10000)⟩⟩, ⟨.polynomial 7, [12, 74, 2, 80, 11, 76, 43], ⟨46, true, (145641/1000000)⟩⟩, ⟨.polynomial 8, [11, 75, 61, 81, 9, 77, 52], ⟨129, true, (9979/40000)⟩⟩, ⟨.polynomial 8, [12, 76, 62, 82, 10, 78, 45], ⟨56, true, (151911/1000000)⟩⟩, ⟨.polynomial 33, [75, 16, 67, 19, 13, 80, 51], ⟨57, true, (125047/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (125047/1000000)⟩, ⟨56, true, (151911/1000000)⟩, ⟨129, true, (9979/40000)⟩, ⟨46, true, (145641/1000000)⟩, ⟨68, true, (1323/10000)⟩, ⟨156, true, (111911/1000000)⟩, ⟨149, true, (101447/1000000)⟩, ⟨146, true, (55437/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [18, 75, 17, 76, 81, 14, 58], ⟨147, true, (91849/500000)⟩⟩, ⟨.polynomial 34, [19, 13, 7, 20, 80, 77, 51], ⟨49, true, (231431/1000000)⟩⟩, ⟨.polynomial 35, [83, 14, 35, 78, 0, 77, 60], ⟨479, true, (2277/20000)⟩⟩, ⟨.polynomial 46, [14, 78, 29, 70, 35, 32, 54], ⟨578, true, (96033/1000000)⟩⟩, ⟨.polynomial 41, [24, 4, 79], ⟨25, true, (34231/100000)⟩⟩, ⟨.polynomial 11, [8, 85, 12], ⟨14, true, (69903/200000)⟩⟩, ⟨.polynomial 12, [7, 86, 11], ⟨15, true, (178411/500000)⟩⟩, ⟨.polynomial 42, [87, 11, 69], ⟨18, true, (3183/10000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (3183/10000)⟩, ⟨15, true, (178411/500000)⟩, ⟨14, true, (69903/200000)⟩, ⟨25, true, (34231/100000)⟩, ⟨578, true, (96033/1000000)⟩, ⟨479, true, (2277/20000)⟩, ⟨49, true, (231431/1000000)⟩, ⟨147, true, (91849/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [17, 43, 7], ⟨124, true, (248379/500000)⟩⟩, ⟨.polynomial 47, [38, 5, 69], ⟨568, true, (88973/250000)⟩⟩, ⟨.polynomial 13, [27, 54], ⟨127, true, (216589/1000000)⟩⟩, ⟨.polynomial 43, [3, 55], ⟨128, true, (9633/40000)⟩⟩, ⟨.polynomial 15, [29, 65], ⟨79, true, (164987/1000000)⟩⟩, ⟨.polynomial 16, [24, 64], ⟨248, true, (119107/1000000)⟩⟩, ⟨.polynomial 44, [4, 63], ⟨258, true, (1309/10000)⟩⟩, ⟨.polynomial 17, [8], ⟨13, true, (178411/500000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (178411/500000)⟩, ⟨258, true, (1309/10000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨79, true, (164987/1000000)⟩, ⟨128, true, (9633/40000)⟩, ⟨127, true, (216589/1000000)⟩, ⟨568, true, (88973/250000)⟩, ⟨124, true, (248379/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [75, 25, 97, 36, 9, 30, 84], ⟨157, true, (20943/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [76, 26, 98, 37, 18, 30, 58], ⟨567, true, (83443/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [75, 88, 98, 46, 12, 91], ⟨146, true, (110887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [76, 89, 99, 47, 12, 90], ⟨156, true, (111917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [76, 0, 100, 21, 102, 4], ⟨36, true, (18561/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [77, 1, 101, 22, 75, 67], ⟨568, false, (2317/3125)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [75, 83, 100, 102, 42, 11, 96], ⟨267, true, (31557/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [76, 84, 101, 103, 106, 11, 31], ⟨268, true, (133299/1000000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (133299/1000000)⟩, ⟨267, true, (31557/250000)⟩, ⟨568, false, (2317/3125)⟩, ⟨36, true, (18561/125000)⟩, ⟨156, true, (111917/1000000)⟩, ⟨146, true, (110887/1000000)⟩, ⟨567, true, (83443/500000)⟩, ⟨157, true, (20943/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨268, true, (133299/1000000)⟩, ⟨267, true, (31557/250000)⟩, ⟨568, false, (2317/3125)⟩, ⟨36, true, (18561/125000)⟩, ⟨146, true, (110887/1000000)⟩, ⟨567, true, (83443/500000)⟩, ⟨157, true, (20943/100000)⟩, ⟨258, true, (1309/10000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨79, true, (164987/1000000)⟩, ⟨128, true, (9633/40000)⟩, ⟨127, true, (216589/1000000)⟩, ⟨124, true, (248379/500000)⟩, ⟨25, true, (34231/100000)⟩, ⟨578, true, (96033/1000000)⟩, ⟨479, true, (2277/20000)⟩, ⟨147, true, (91849/500000)⟩, ⟨57, true, (125047/1000000)⟩, ⟨56, true, (151911/1000000)⟩, ⟨129, true, (9979/40000)⟩, ⟨46, true, (145641/1000000)⟩, ⟨247, true, (96489/1000000)⟩, ⟨468, true, (10811/31250)⟩, ⟨259, true, (82063/250000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 20, 21, 23, 24, 25, 26, 27, 33, 35, 36, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [37, 45, 61, 63, 64, 16, 15], ⟨467, true, (23387/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 17, 12, 22, 24, 50, 49], ⟨579, true, (4447/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [36, 8, 13, 60, 61, 14], ⟨247, true, (96503/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,6, false⟩, [36, 8, 4, 61, 30, 42], ⟨67, false, (66211/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [37, 9, 5, 62, 12, 54, 26], ⟨478, true, (136111/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [37, 3, 62, 63, 72, 23, 66], ⟨67, true, (4011/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [8, 50, 20, 11, 19, 73, 72], ⟨27, true, (124271/1000000)⟩⟩, ⟨.polynomial 23, [0, 24, 65], ⟨25, true, (171159/500000)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (171159/500000)⟩, ⟨27, true, (124271/1000000)⟩, ⟨67, true, (4011/40000)⟩, ⟨478, true, (136111/1000000)⟩, ⟨67, false, (66211/250000)⟩, ⟨247, true, (96503/1000000)⟩, ⟨579, true, (4447/31250)⟩, ⟨467, true, (23387/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [28, 71, 12], ⟨14, true, (43691/125000)⟩⟩, ⟨.polynomial 27, [72, 3, 56], ⟨17, true, (11451/40000)⟩⟩, ⟨.polynomial 48, [7, 21, 26], ⟨124, true, (49679/100000)⟩⟩, ⟨.polynomial 38, [8, 68, 26], ⟨249, true, (303353/1000000)⟩⟩, ⟨.polynomial 28, [70, 23, 18], ⟨125, true, (519019/1000000)⟩⟩, ⟨.polynomial 29, [71, 14, 18], ⟨256, true, (193057/500000)⟩⟩, ⟨.polynomial 30, [72, 71, 12], ⟨259, true, (20519/62500)⟩⟩, ⟨.polynomial 31, [14, 10, 59], ⟨468, true, (173023/500000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (173023/500000)⟩, ⟨259, true, (20519/62500)⟩, ⟨256, true, (193057/500000)⟩, ⟨125, true, (519019/1000000)⟩, ⟨249, true, (303353/1000000)⟩, ⟨124, true, (49679/100000)⟩, ⟨17, true, (11451/40000)⟩, ⟨14, true, (43691/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [21, 30, 60], ⟨568, true, (355919/1000000)⟩⟩, ⟨.polynomial 49, [76, 28, 6, 75, 51], ⟨247, true, (48253/500000)⟩⟩, ⟨.polynomial 45, [25, 37, 3, 28, 52], ⟨289, true, (66553/500000)⟩⟩, ⟨.polynomial 4, [10, 73, 82, 75, 60], ⟨146, true, (110889/1000000)⟩⟩, ⟨.polynomial 32, [11, 68, 82, 72, 60], ⟨149, true, (50731/500000)⟩⟩, ⟨.polynomial 51, [39, 68, 84, 26, 17], ⟨156, true, (22389/200000)⟩⟩, ⟨.polynomial 40, [40, 68, 85, 5, 46], ⟨68, true, (8273/62500)⟩⟩, ⟨.polynomial 7, [12, 84, 2, 90, 11, 86, 54], ⟨46, true, (145677/1000000)⟩⟩]
def state42 : List Endpoint := [⟨46, true, (145677/1000000)⟩, ⟨68, true, (8273/62500)⟩, ⟨156, true, (22389/200000)⟩, ⟨149, true, (50731/500000)⟩, ⟨146, true, (110889/1000000)⟩, ⟨289, true, (66553/500000)⟩, ⟨247, true, (48253/500000)⟩, ⟨568, true, (355919/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [11, 85, 72, 91, 9, 87, 63], ⟨129, true, (249511/1000000)⟩⟩, ⟨.polynomial 8, [12, 86, 73, 92, 10, 88, 56], ⟨56, true, (151933/1000000)⟩⟩, ⟨.polynomial 33, [85, 16, 78, 19, 13, 90, 62], ⟨57, true, (62529/500000)⟩⟩, ⟨.polynomial 10, [18, 85, 17, 86, 91, 14, 69], ⟨147, true, (7349/40000)⟩⟩, ⟨.polynomial 34, [19, 13, 7, 20, 90, 87, 62], ⟨49, true, (231507/1000000)⟩⟩, ⟨.polynomial 35, [93, 14, 38, 88, 0, 87, 71], ⟨479, true, (11387/100000)⟩⟩, ⟨.polynomial 46, [14, 88, 30, 81, 38, 35, 65], ⟨578, true, (9609/100000)⟩⟩, ⟨.polynomial 41, [24, 4, 89], ⟨25, true, (342329/1000000)⟩⟩]
def state43 : List Endpoint := [⟨25, true, (342329/1000000)⟩, ⟨578, true, (9609/100000)⟩, ⟨479, true, (11387/100000)⟩, ⟨49, true, (231507/1000000)⟩, ⟨147, true, (7349/40000)⟩, ⟨57, true, (62529/500000)⟩, ⟨56, true, (151933/1000000)⟩, ⟨129, true, (249511/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨25, true, (342329/1000000)⟩, ⟨578, true, (9609/100000)⟩, ⟨479, true, (11387/100000)⟩, ⟨147, true, (7349/40000)⟩, ⟨57, true, (62529/500000)⟩, ⟨56, true, (151933/1000000)⟩, ⟨129, true, (249511/1000000)⟩, ⟨46, true, (145677/1000000)⟩, ⟨68, true, (8273/62500)⟩, ⟨156, true, (22389/200000)⟩, ⟨146, true, (110889/1000000)⟩, ⟨289, true, (66553/500000)⟩, ⟨247, true, (48253/500000)⟩, ⟨468, true, (173023/500000)⟩, ⟨259, true, (20519/62500)⟩, ⟨256, true, (193057/500000)⟩, ⟨125, true, (519019/1000000)⟩, ⟨17, true, (11451/40000)⟩, ⟨27, true, (124271/1000000)⟩, ⟨36, true, (18561/125000)⟩, ⟨567, true, (83443/500000)⟩, ⟨127, true, (216589/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 22, 25, 35, 37, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [7, 61, 10], ⟨14, true, (174783/500000)⟩⟩, ⟨.polynomial 12, [6, 62, 10], ⟨15, true, (178439/500000)⟩⟩, ⟨.polynomial 42, [63, 10, 46], ⟨18, true, (9949/31250)⟩⟩, ⟨.polynomial 50, [15, 24, 6], ⟨124, true, (24841/50000)⟩⟩, ⟨.polynomial 47, [24, 5, 46], ⟨568, true, (44497/125000)⟩⟩, ⟨.polynomial 13, [22, 31], ⟨127, true, (43319/200000)⟩⟩, ⟨.polynomial 43, [3, 32], ⟨128, true, (60219/250000)⟩⟩, ⟨.polynomial 15, [24, 42], ⟨79, true, (164991/1000000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (164991/1000000)⟩, ⟨128, true, (60219/250000)⟩, ⟨127, true, (43319/200000)⟩, ⟨568, true, (44497/125000)⟩, ⟨124, true, (24841/50000)⟩, ⟨18, true, (9949/31250)⟩, ⟨15, true, (178439/500000)⟩, ⟨14, true, (174783/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 16, [21, 41], ⟨248, true, (5957/50000)⟩⟩, ⟨.polynomial 44, [4, 40], ⟨258, true, (130931/1000000)⟩⟩, ⟨.polynomial 17, [8], ⟨13, true, (178439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [52, 23, 73, 29, 9, 27, 61], ⟨157, true, (104727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [53, 24, 74, 30, 17, 27, 35], ⟨567, true, (83447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [52, 65, 74, 32, 12, 67], ⟨146, true, (55447/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [52, 23, 75, 19, 77, 3], ⟨36, true, (148513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [53, 24, 76, 20, 51, 43], ⟨568, false, (741439/1000000)⟩⟩]
def state45 : List Endpoint := [⟨568, false, (741439/1000000)⟩, ⟨36, true, (148513/1000000)⟩, ⟨146, true, (55447/500000)⟩, ⟨567, true, (83447/500000)⟩, ⟨157, true, (104727/500000)⟩, ⟨13, true, (178439/500000)⟩, ⟨258, true, (130931/1000000)⟩, ⟨248, true, (5957/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [51, 59, 75, 77, 34, 10, 71], ⟨267, true, (126231/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [52, 60, 76, 78, 81, 10, 28], ⟨268, true, (133337/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [53, 61, 77, 79, 80, 21, 20], ⟨467, true, (23389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 22, 13, 31, 33, 66, 65], ⟨579, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [52, 8, 14, 76, 77, 16], ⟨247, true, (96511/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,6, false⟩, [52, 8, 4, 77, 46, 58], ⟨67, false, (264843/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [53, 9, 5, 78, 13, 70, 35], ⟨478, true, (136133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [53, 3, 78, 79, 88, 28, 82], ⟨67, true, (50139/500000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (50139/500000)⟩, ⟨478, true, (136133/1000000)⟩, ⟨67, false, (264843/1000000)⟩, ⟨247, true, (96511/1000000)⟩, ⟨579, true, (71161/500000)⟩, ⟨467, true, (23389/200000)⟩, ⟨268, true, (133337/1000000)⟩, ⟨267, true, (126231/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [8, 66, 25, 11, 24, 89, 88], ⟨27, true, (124273/1000000)⟩⟩, ⟨.polynomial 23, [0, 29, 81], ⟨25, true, (342331/1000000)⟩⟩, ⟨.polynomial 25, [33, 87, 12], ⟨14, true, (349571/1000000)⟩⟩, ⟨.polynomial 27, [88, 3, 72], ⟨17, true, (143139/500000)⟩⟩, ⟨.polynomial 48, [7, 22, 31], ⟨124, true, (496831/1000000)⟩⟩, ⟨.polynomial 38, [8, 84, 31], ⟨249, true, (303381/1000000)⟩⟩, ⟨.polynomial 28, [86, 24, 18], ⟨125, true, (519049/1000000)⟩⟩, ⟨.polynomial 29, [87, 14, 18], ⟨256, true, (3089/8000)⟩⟩]
def state47 : List Endpoint := [⟨256, true, (3089/8000)⟩, ⟨125, true, (519049/1000000)⟩, ⟨249, true, (303381/1000000)⟩, ⟨124, true, (496831/1000000)⟩, ⟨17, true, (143139/500000)⟩, ⟨14, true, (349571/1000000)⟩, ⟨25, true, (342331/1000000)⟩, ⟨27, true, (124273/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [88, 87, 12], ⟨259, true, (164161/500000)⟩⟩, ⟨.polynomial 31, [14, 10, 75], ⟨468, true, (173039/500000)⟩⟩, ⟨.polynomial 39, [21, 35, 76], ⟨568, true, (22249/62500)⟩⟩, ⟨.polynomial 49, [92, 29, 6, 91, 67], ⟨247, true, (1508/15625)⟩⟩, ⟨.polynomial 45, [26, 42, 3, 29, 68], ⟨289, true, (66573/500000)⟩⟩, ⟨.polynomial 4, [10, 89, 98, 91, 76], ⟨146, true, (22179/200000)⟩⟩, ⟨.polynomial 32, [11, 84, 98, 88, 76], ⟨149, true, (25367/250000)⟩⟩, ⟨.polynomial 51, [44, 84, 100, 26, 17], ⟨156, true, (27989/250000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (27989/250000)⟩, ⟨149, true, (25367/250000)⟩, ⟨146, true, (22179/200000)⟩, ⟨289, true, (66573/500000)⟩, ⟨247, true, (1508/15625)⟩, ⟨568, true, (22249/62500)⟩, ⟨468, true, (173039/500000)⟩, ⟨259, true, (164161/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨156, true, (27989/250000)⟩, ⟨149, true, (25367/250000)⟩, ⟨146, true, (22179/200000)⟩, ⟨289, true, (66573/500000)⟩, ⟨247, true, (1508/15625)⟩, ⟨568, true, (22249/62500)⟩, ⟨468, true, (173039/500000)⟩, ⟨259, true, (164161/500000)⟩, ⟨256, true, (3089/8000)⟩, ⟨125, true, (519049/1000000)⟩, ⟨249, true, (303381/1000000)⟩, ⟨124, true, (496831/1000000)⟩, ⟨17, true, (143139/500000)⟩, ⟨14, true, (349571/1000000)⟩, ⟨25, true, (342331/1000000)⟩, ⟨27, true, (124273/1000000)⟩, ⟨268, true, (133337/1000000)⟩, ⟨267, true, (126231/1000000)⟩, ⟨36, true, (148513/1000000)⟩, ⟨567, true, (83447/500000)⟩, ⟨248, true, (5957/50000)⟩, ⟨79, true, (164991/1000000)⟩, ⟨127, true, (43319/200000)⟩, ⟨56, true, (151933/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (276011681/787512500)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 25, 27, 31, 32, 34, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 40, [23, 46, 63, 5, 24], ⟨68, true, (13239/100000)⟩⟩, ⟨.polynomial 7, [12, 62, 2, 68, 11, 64, 32], ⟨46, true, (145689/1000000)⟩⟩, ⟨.polynomial 8, [11, 63, 50, 69, 9, 65, 33], ⟨56, true, (151941/1000000)⟩⟩, ⟨.polynomial 33, [62, 15, 55, 18, 12, 67, 39], ⟨57, true, (62531/500000)⟩⟩, ⟨.polynomial 10, [17, 62, 16, 63, 68, 13, 46], ⟨147, true, (22967/125000)⟩⟩, ⟨.polynomial 34, [18, 12, 6, 19, 67, 64, 39], ⟨49, true, (46307/200000)⟩⟩, ⟨.polynomial 35, [70, 13, 27, 65, 0, 64, 48], ⟨479, true, (56939/500000)⟩⟩, ⟨.polynomial 46, [13, 65, 23, 58, 27, 26, 42], ⟨578, true, (96109/1000000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (96109/1000000)⟩, ⟨479, true, (56939/500000)⟩, ⟨49, true, (46307/200000)⟩, ⟨147, true, (22967/125000)⟩, ⟨57, true, (62531/500000)⟩, ⟨56, true, (151941/1000000)⟩, ⟨46, true, (145689/1000000)⟩, ⟨68, true, (13239/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [23, 4, 66], ⟨25, true, (68467/200000)⟩⟩, ⟨.polynomial 11, [7, 72, 11], ⟨14, true, (21849/62500)⟩⟩, ⟨.polynomial 12, [7, 73, 10], ⟨15, true, (356897/1000000)⟩⟩, ⟨.polynomial 42, [74, 10, 57], ⟨18, true, (31839/100000)⟩⟩, ⟨.polynomial 50, [16, 34, 7], ⟨124, true, (496843/1000000)⟩⟩, ⟨.polynomial 13, [25, 41], ⟨127, true, (216597/1000000)⟩⟩, ⟨.polynomial 43, [2, 42], ⟨128, true, (240893/1000000)⟩⟩, ⟨.polynomial 15, [27, 52], ⟨79, true, (2578/15625)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (2578/15625)⟩, ⟨128, true, (240893/1000000)⟩, ⟨127, true, (216597/1000000)⟩, ⟨124, true, (496843/1000000)⟩, ⟨18, true, (31839/100000)⟩, ⟨15, true, (356897/1000000)⟩, ⟨14, true, (21849/62500)⟩, ⟨25, true, (68467/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [22, 51], ⟨248, true, (119151/1000000)⟩⟩, ⟨.polynomial 17, [6], ⟨13, true, (356897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [61, 22, 82, 33, 7, 27, 70], ⟨157, true, (209463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [62, 23, 83, 34, 16, 27, 44], ⟨567, true, (166897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [61, 74, 83, 38, 10, 76], ⟨146, true, (110897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [61, 21, 84, 18, 86, 3], ⟨36, true, (148521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 5,8, false⟩, [62, 22, 85, 19, 60, 52], ⟨568, false, (370719/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [60, 68, 84, 86, 89, 8, 26], ⟨268, true, (133349/1000000)⟩⟩]
def state51 : List Endpoint := [⟨268, true, (133349/1000000)⟩, ⟨568, false, (370719/500000)⟩, ⟨36, true, (148521/1000000)⟩, ⟨146, true, (110897/1000000)⟩, ⟨567, true, (166897/1000000)⟩, ⟨157, true, (209463/1000000)⟩, ⟨13, true, (356897/1000000)⟩, ⟨248, true, (119151/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [61, 69, 85, 87, 88, 19, 17], ⟨467, true, (2339/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 20, 11, 29, 32, 74, 73], ⟨579, true, (142329/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [60, 7, 12, 84, 85, 13], ⟨247, true, (48257/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 0,6, false⟩, [60, 7, 44, 85, 54, 66], ⟨67, false, (132421/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [61, 8, 45, 86, 11, 78, 34], ⟨478, true, (136141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,6, true⟩, [61, 3, 86, 87, 96, 26, 90], ⟨67, true, (100279/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [7, 74, 22, 10, 21, 97, 96], ⟨27, true, (62137/500000)⟩⟩, ⟨.polynomial 22, [0, 95, 4], ⟨24, true, (78447/250000)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (78447/250000)⟩, ⟨27, true, (62137/500000)⟩, ⟨67, true, (100279/1000000)⟩, ⟨478, true, (136141/1000000)⟩, ⟨67, false, (132421/500000)⟩, ⟨247, true, (48257/500000)⟩, ⟨579, true, (142329/1000000)⟩, ⟨467, true, (2339/20000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨24, true, (78447/250000)⟩, ⟨27, true, (62137/500000)⟩, ⟨67, true, (100279/1000000)⟩, ⟨478, true, (136141/1000000)⟩, ⟨67, false, (132421/500000)⟩, ⟨247, true, (48257/500000)⟩, ⟨579, true, (142329/1000000)⟩, ⟨467, true, (2339/20000)⟩, ⟨268, true, (133349/1000000)⟩, ⟨36, true, (148521/1000000)⟩, ⟨146, true, (110897/1000000)⟩, ⟨567, true, (166897/1000000)⟩, ⟨157, true, (209463/1000000)⟩, ⟨248, true, (119151/1000000)⟩, ⟨79, true, (2578/15625)⟩, ⟨127, true, (216597/1000000)⟩, ⟨578, true, (96109/1000000)⟩, ⟨57, true, (62531/500000)⟩, ⟨56, true, (151941/1000000)⟩, ⟨46, true, (145689/1000000)⟩, ⟨267, true, (126231/1000000)⟩, ⟨156, false, (178397/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨356, false, (752987/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨246, false, (581082018142303/866263750000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 24, 28, 29, 30, 49, 56, 57, 58, 60, 61, 63, 65, 66, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 23, [1, 17, 48], ⟨25, true, (5349/15625)⟩⟩, ⟨.polynomial 25, [20, 54, 11], ⟨14, true, (174793/500000)⟩⟩, ⟨.polynomial 27, [55, 4, 40], ⟨17, true, (286279/1000000)⟩⟩, ⟨.polynomial 28, [51, 18, 15], ⟨125, true, (25953/50000)⟩⟩, ⟨.polynomial 29, [52, 24, 15], ⟨256, true, (24133/62500)⟩⟩, ⟨.polynomial 30, [53, 52, 11], ⟨259, true, (328329/1000000)⟩⟩, ⟨.polynomial 31, [13, 9, 41], ⟨468, true, (346091/1000000)⟩⟩, ⟨.polynomial 39, [18, 23, 42], ⟨568, true, (178003/500000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (178003/500000)⟩, ⟨468, true, (346091/1000000)⟩, ⟨259, true, (328329/1000000)⟩, ⟨256, true, (24133/62500)⟩, ⟨125, true, (25953/50000)⟩, ⟨17, true, (286279/1000000)⟩, ⟨14, true, (174793/500000)⟩, ⟨25, true, (5349/15625)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 32, [6, 47, 60, 51, 40], ⟨149, true, (10147/100000)⟩⟩, ⟨.polynomial 51, [27, 47, 62, 20, 13], ⟨156, true, (2799/25000)⟩⟩, ⟨.polynomial 40, [28, 47, 63, 2, 31], ⟨68, true, (66199/500000)⟩⟩, ⟨.polynomial 8, [7, 62, 50, 67, 5, 64, 37], ⟨56, true, (151943/1000000)⟩⟩, ⟨.polynomial 33, [61, 9, 55, 13, 8, 66, 42], ⟨57, true, (125063/1000000)⟩⟩, ⟨.polynomial 10, [11, 61, 10, 62, 67, 9, 46], ⟨147, true, (9187/50000)⟩⟩, ⟨.polynomial 34, [12, 8, 5, 13, 66, 63, 42], ⟨49, true, (46309/200000)⟩⟩, ⟨.polynomial 35, [69, 9, 29, 64, 0, 63, 48], ⟨479, true, (2847/25000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (2847/25000)⟩, ⟨49, true, (46309/200000)⟩, ⟨147, true, (9187/50000)⟩, ⟨57, true, (125063/1000000)⟩, ⟨56, true, (151943/1000000)⟩, ⟨68, true, (66199/500000)⟩, ⟨156, true, (2799/25000)⟩, ⟨149, true, (10147/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 46, [9, 64, 24, 58, 29, 27, 45], ⟨578, true, (24029/250000)⟩⟩, ⟨.polynomial 52, [72, 52, 5, 61, 26, 0, 40], ⟨78, true, (47943/500000)⟩⟩, ⟨.polynomial 41, [19, 5, 66], ⟨25, true, (342337/1000000)⟩⟩, ⟨.polynomial 53, [73, 1, 22], ⟨48, true, (325027/1000000)⟩⟩, ⟨.polynomial 12, [8, 73, 10], ⟨15, true, (356903/1000000)⟩⟩, ⟨.polynomial 13, [18, 45], ⟨127, true, (108299/500000)⟩⟩, ⟨.polynomial 16, [15, 51], ⟨248, true, (23831/200000)⟩⟩, ⟨.polynomial 17, [2], ⟨13, true, (356903/1000000)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (356903/1000000)⟩, ⟨248, true, (23831/200000)⟩, ⟨127, true, (108299/500000)⟩, ⟨15, true, (356903/1000000)⟩, ⟨48, true, (325027/1000000)⟩, ⟨25, true, (342337/1000000)⟩, ⟨78, true, (47943/500000)⟩, ⟨578, true, (24029/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨13, true, (356903/1000000)⟩, ⟨248, true, (23831/200000)⟩, ⟨127, true, (108299/500000)⟩, ⟨15, true, (356903/1000000)⟩, ⟨48, true, (325027/1000000)⟩, ⟨25, true, (342337/1000000)⟩, ⟨78, true, (47943/500000)⟩, ⟨479, true, (2847/25000)⟩, ⟨147, true, (9187/50000)⟩, ⟨56, true, (151943/1000000)⟩, ⟨68, true, (66199/500000)⟩, ⟨468, true, (346091/1000000)⟩, ⟨259, true, (328329/1000000)⟩, ⟨256, true, (24133/62500)⟩, ⟨17, true, (286279/1000000)⟩, ⟨24, true, (78447/250000)⟩, ⟨27, true, (62137/500000)⟩, ⟨247, true, (48257/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨256, false, (2232030824053/3451250000000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 17, 18, 19, 21, 24, 25, 29, 46, 49, 51, 54, 55, 58, 59, 60, 63, 64, 65, 69, 70, 71, 72, 74, 75, 76, 77, 78, 81] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [23, 17, 37, 16, 9, 13, 18], ⟨567, true, (83449/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,7, false⟩, [23, 26, 35, 37, 17, 3, 32], ⟨267, true, (15779/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 4,7, true⟩, [24, 27, 36, 38, 39, 10, 9], ⟨467, true, (116951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [24, 11, 5, 20, 15, 30, 29], ⟨579, true, (35583/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [24, 3, 2, 36, 5, 32, 15], ⟨478, true, (8509/62500)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (8509/62500)⟩, ⟨579, true, (35583/250000)⟩, ⟨467, true, (116951/1000000)⟩, ⟨267, true, (15779/125000)⟩, ⟨567, true, (83449/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-356903/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-325027/1000000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-356903/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-328329/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-346091/1000000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-66199/500000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-8509/62500),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-35583/250000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-286279/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-9187/50000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-47943/500000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-151943/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-342337/1000000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-116951/1000000),[])]
def factor35 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation37
def factor37 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor38 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-78447/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (356903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((356903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (325027/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((325027/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (356903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((356903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (328329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((328329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (346091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((346091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨68, true, (66199/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((66199/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (8509/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((8509/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (35583/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((35583/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (286279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((286279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (9187/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((9187/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (47943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((47943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (151943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((151943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (342337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((342337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (116951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((116951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation37.terms (by simpa [CoordinateRelation37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (78447/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((78447/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5277/40000),(179201/1000000)), ((118287/500000),(169929/500000)), ((100117/125000),(844649/1000000)), ((308321/500000),(7481/10000)), ((831077/1000000),(214707/250000)), ((727627/1000000),(7481/10000)), ((150931/1000000),(165109/1000000)), ((257709/500000),(535891/1000000)), ((8641/20000),(60811/100000)), ((344053/1000000),(132841/250000)), ((48251/50000),1), ((9341/62500),(140457/500000)), ((244817/500000),(103477/200000)), ((991199/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((219859/500000),(220/251)), ((236991/500000),(220/251)), ((76029/125000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(137867/250000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(469301/1000000)⟩, ⟨0,5,true,(530699/1000000)⟩, ⟨1,3,true,(219859/500000)⟩, ⟨1,11,false,(137867/250000)⟩, ⟨2,4,true,(236991/500000)⟩, ⟨3,0,false,(48971/125000)⟩, ⟨3,5,true,(76029/125000)⟩, ⟨3,12,true,(370523/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((28261/62500),(220/251)), ((174713/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(540377/1000000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((702049/1000000),1), ((31/251),(120409/250000)), ((370523/1000000),(274083/500000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(174713/250000)⟩, ⟨4,12,false,(274083/500000)⟩, ⟨5,5,false,(204049/250000)⟩, ⟨5,13,true,(879949/1000000)⟩, ⟨6,3,true,(28261/62500)⟩, ⟨6,6,false,(540377/1000000)⟩, ⟨6,11,false,(120409/250000)⟩, ⟨7,6,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((28261/62500),(220/251)), ((174713/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(132513/250000)), ((255903/1000000),(585069/1000000)), ((82657/200000),(211229/250000)), ((102747/500000),(683403/1000000)), ((702049/1000000),1), ((31/251),(120409/250000)), ((370523/1000000),(274083/500000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨8,6,false,(132513/250000)⟩, ⟨8,7,false,(585069/1000000)⟩, ⟨9,7,true,(255903/1000000)⟩, ⟨10,8,false,(211229/250000)⟩, ⟨11,9,false,(89837/125000)⟩, ⟨12,8,true,(82657/200000)⟩, ⟨13,9,false,(683403/1000000)⟩, ⟨14,9,true,(102747/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(264731/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((28261/62500),(220/251)), ((174713/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(105767/500000)), ((478433/1000000),(585069/1000000)), ((82657/200000),(688227/1000000)), ((102747/500000),(683403/1000000)), ((702049/1000000),1), ((31/251),(120409/250000)), ((210761/500000),(274083/500000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨15,0,false,(61061/200000)⟩, ⟨15,6,false,(28821/100000)⟩, ⟨15,7,true,(215559/500000)⟩, ⟨16,0,false,(264731/1000000)⟩, ⟨16,6,false,(105767/500000)⟩, ⟨16,7,true,(478433/1000000)⟩, ⟨16,12,true,(210761/500000)⟩, ⟨17,8,false,(688227/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(264731/1000000)), ((31/251),(105039/200000)), ((174713/250000),(865741/1000000)), ((28261/62500),(197661/250000)), ((174713/250000),(865741/1000000)), ((76029/125000),(204049/250000)), ((134259/1000000),(105767/500000)), ((478433/1000000),(585069/1000000)), ((82657/200000),(688227/1000000)), ((102747/500000),(683403/1000000)), ((211/250),1), ((31/251),(120409/250000)), ((210761/500000),(274083/500000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨18,3,false,(204049/250000)⟩, ⟨19,2,true,(174713/250000)⟩, ⟨20,1,false,(136057/250000)⟩, ⟨21,10,true,(211/250)⟩, ⟨22,1,false,(105039/200000)⟩, ⟨23,2,false,(865741/1000000)⟩, ⟨24,4,false,(865741/1000000)⟩, ⟨25,3,false,(197661/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128039/1000000),(264731/1000000)), ((153887/1000000),(257221/500000)), ((174713/250000),(865741/1000000)), ((28261/62500),(197661/250000)), ((174713/250000),(865741/1000000)), ((345321/500000),(197661/250000)), ((134259/1000000),(105767/500000)), ((478433/1000000),(115687/200000)), ((82657/200000),(688227/1000000)), ((102747/500000),(683403/1000000)), ((211/250),1), ((31/251),(465617/1000000)), ((210761/500000),(274083/500000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨26,5,false,(197661/250000)⟩, ⟨27,1,true,(139401/1000000)⟩, ⟨28,5,true,(345321/500000)⟩, ⟨28,7,false,(115687/200000)⟩, ⟨29,0,true,(128039/1000000)⟩, ⟨29,1,false,(257221/500000)⟩, ⟨30,1,true,(153887/1000000)⟩, ⟨1,11,false,(465617/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128039/1000000),(264731/1000000)), ((153887/1000000),(257221/500000)), ((174713/250000),(859091/1000000)), ((52163/100000),(197661/250000)), ((749851/1000000),(865741/1000000)), ((345321/500000),(197661/250000)), ((134259/1000000),(105767/500000)), ((478433/1000000),(115687/200000)), ((82657/200000),(688227/1000000)), ((102747/500000),(683403/1000000)), ((433119/500000),1), ((32661/250000),(195441/500000)), ((210761/500000),(134353/250000)), ((59293/62500),1)]
def cutGroup6 : List Cut := [⟨31,11,true,(32661/250000)⟩, ⟨4,4,true,(749851/1000000)⟩, ⟨4,12,false,(134353/250000)⟩, ⟨32,2,false,(859091/1000000)⟩, ⟨32,10,true,(433119/500000)⟩, ⟨5,13,true,(59293/62500)⟩, ⟨6,3,true,(52163/100000)⟩, ⟨6,11,false,(195441/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128039/1000000),(264731/1000000)), ((153887/1000000),(257221/500000)), ((174713/250000),(859091/1000000)), ((52163/100000),(197661/250000)), ((749851/1000000),(865741/1000000)), ((140251/200000),(197661/250000)), ((28071/200000),(105767/500000)), ((478433/1000000),(276609/500000)), ((8641/20000),(688227/1000000)), ((344053/1000000),(75863/125000)), ((433119/500000),1), ((32661/250000),(195441/500000)), ((210761/500000),(134353/250000)), ((59293/62500),1)]
def cutGroup7 : List Cut := [⟨7,6,true,(28071/200000)⟩, ⟨8,5,true,(140251/200000)⟩, ⟨8,7,false,(276609/500000)⟩, ⟨11,9,false,(679591/1000000)⟩, ⟨12,8,true,(8641/20000)⟩, ⟨13,9,false,(75863/125000)⟩, ⟨14,9,true,(4501/20000)⟩, ⟨33,9,true,(344053/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128039/1000000),(179201/1000000)), ((153887/1000000),(257221/500000)), ((174713/250000),(859091/1000000)), ((52163/100000),(197661/250000)), ((749851/1000000),(865741/1000000)), ((140251/200000),(197661/250000)), ((28071/200000),(165109/1000000)), ((257709/500000),(276609/500000)), ((8641/20000),(60811/100000)), ((344053/1000000),(132841/250000)), ((433119/500000),1), ((32661/250000),(195441/500000)), ((244817/500000),(134353/250000)), ((59293/62500),1)]
def cutGroup8 : List Cut := [⟨34,9,false,(56849/100000)⟩, ⟨15,0,false,(128653/500000)⟩, ⟨35,9,false,(132841/250000)⟩, ⟨16,0,false,(179201/1000000)⟩, ⟨16,6,false,(165109/1000000)⟩, ⟨16,7,true,(257709/500000)⟩, ⟨16,12,true,(244817/500000)⟩, ⟨17,8,false,(60811/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32969/250000),(179201/1000000)), ((153887/1000000),(340121/1000000)), ((749851/1000000),(214707/250000)), ((52163/100000),(7481/10000)), ((749851/1000000),(214707/250000)), ((140251/200000),(197661/250000)), ((28071/200000),(165109/1000000)), ((257709/500000),(276609/500000)), ((8641/20000),(60811/100000)), ((344053/1000000),(132841/250000)), ((433119/500000),1), ((32969/250000),(195441/500000)), ((244817/500000),(134353/250000)), ((59293/62500),1)]
def cutGroup9 : List Cut := [⟨19,2,true,(749851/1000000)⟩, ⟨19,4,false,(859091/1000000)⟩, ⟨22,0,true,(32969/250000)⟩, ⟨22,1,false,(340121/1000000)⟩, ⟨36,11,true,(32969/250000)⟩, ⟨23,2,false,(214707/250000)⟩, ⟨24,4,false,(214707/250000)⟩, ⟨25,3,false,(7481/10000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5277/40000),(179201/1000000)), ((118287/500000),(169929/500000)), ((100117/125000),(214707/250000)), ((52163/100000),(7481/10000)), ((100117/125000),(214707/250000)), ((727627/1000000),(7481/10000)), ((28071/200000),(165109/1000000)), ((257709/500000),(535891/1000000)), ((8641/20000),(60811/100000)), ((344053/1000000),(132841/250000)), ((433119/500000),1), ((32969/250000),(195441/500000)), ((244817/500000),(134353/250000)), ((59293/62500),1)]
def cutGroup10 : List Cut := [⟨26,4,true,(100117/125000)⟩, ⟨26,5,false,(7481/10000)⟩, ⟨28,5,true,(727627/1000000)⟩, ⟨28,7,false,(535891/1000000)⟩, ⟨37,2,true,(100117/125000)⟩, ⟨29,0,true,(5277/40000)⟩, ⟨29,1,false,(169929/500000)⟩, ⟨38,1,true,(118287/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((5277/40000),(179201/1000000)), ((118287/500000),(169929/500000)), ((100117/125000),(844649/1000000)), ((308321/500000),(7481/10000)), ((817963/1000000),(214707/250000)), ((727627/1000000),(7481/10000)), ((28071/200000),(165109/1000000)), ((257709/500000),(535891/1000000)), ((8641/20000),(60811/100000)), ((344053/1000000),(132841/250000)), ((48251/50000),1), ((9341/62500),(140457/500000)), ((244817/500000),(530499/1000000)), ((59293/62500),1)]
def cutGroup11 : List Cut := [⟨38,3,true,(57521/100000)⟩, ⟨31,11,true,(9341/62500)⟩, ⟨4,4,true,(817963/1000000)⟩, ⟨4,12,false,(530499/1000000)⟩, ⟨32,2,false,(844649/1000000)⟩, ⟨32,3,true,(308321/500000)⟩, ⟨32,10,true,(48251/50000)⟩, ⟨32,11,false,(140457/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨5,4,true,(831077/1000000)⟩, ⟨5,12,false,(103477/200000)⟩, ⟨5,13,true,(991199/1000000)⟩, ⟨7,6,true,(150931/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  exact coordinate_false p hbox hs hstate56


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmmpp
