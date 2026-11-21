module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpp

/-! The scalar contradiction of the RE/HA route Rmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((20161984271183/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((102562933/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((52603043349/690250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1115521500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-4321/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6676057500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (43907157/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((43907157/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (135664239/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((135664239/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28402332821/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28402332821/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 1 true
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (1,[126, 157]), (-1,[127, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (-1,[146, 235]), (-1,[136, 245]), (1,[346, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 6 3 4 7 8
def clause : Clause := [[(1,[347, 568]), (-1,[478, 356]), (-1,[378, 456]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 6 2 4 7 8
def clause : Clause := [[(1,[247, 568]), (-1,[478, 256]), (-1,[278, 456]), (-1,[248, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (-1,[136, 467]), (1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 7 0 2 5 6
def clause : Clause := [[(-1,[25, 167]), (-1,[256, 17]), (-1,[56, 127]), (1,[26, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 39, 36], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [6, 38, 20], ⟨126, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [58, 51, 57, 55, 17], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 3, [55, 50, 53, 52, 12], ⟨56, true, (98807/1000000)⟩⟩, ⟨.polynomial 4, [60, 44, 59, 48, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [46, 41, 45, 42, 10], ⟨246, true, (26061/200000)⟩⟩, ⟨.polynomial 6, [62, 34, 59, 48, 16], ⟨235, true, (2703/25000)⟩⟩, ⟨.polynomial 7, [60, 34, 4, 36, 9], ⟨36, true, (182063/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (182063/1000000)⟩, ⟨235, true, (2703/25000)⟩, ⟨246, true, (26061/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨56, true, (98807/1000000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨126, false, (65333/100000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 39, 50, 40, 9], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 8, [4, 40, 51, 41, 16], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 9, [61, 4, 60, 50, 26], ⟨146, true, (146227/1000000)⟩⟩, ⟨.polynomial 10, [49, 0, 47, 36, 17], ⟨156, true, (77547/500000)⟩⟩, ⟨.polynomial 11, [52, 30, 47, 1, 10], ⟨147, true, (29901/250000)⟩⟩, ⟨.polynomial 12, [51, 31, 48, 1, 11], ⟨157, true, (60433/500000)⟩⟩, ⟨.polynomial 13, [64, 50, 61, 8, 13], ⟨26, true, (123493/1000000)⟩⟩, ⟨.polynomial 14, [42, 63, 33, 68, 41, 11, 23], ⟨367, true, (128677/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (128677/1000000)⟩, ⟨26, true, (123493/1000000)⟩, ⟨157, true, (60433/500000)⟩, ⟨147, true, (29901/250000)⟩, ⟨156, true, (77547/500000)⟩, ⟨146, true, (146227/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 63, 41, 1, 54, 66, 22], ⟨56, true, (142181/1000000)⟩⟩, ⟨.polynomial 16, [58, 63, 42, 71, 57, 65, 22], ⟨47, true, (3387/31250)⟩⟩, ⟨.polynomial 17, [69, 55, 65, 59, 68, 56, 33], ⟨146, true, (19611/100000)⟩⟩, ⟨.polynomial 18, [51, 56, 0, 12, 46, 60, 24], ⟨346, true, (155567/1000000)⟩⟩, ⟨.polynomial 19, [61, 47, 44, 15, 57, 52, 22], ⟨246, true, (68017/500000)⟩⟩, ⟨.polynomial 20, [14, 2, 58, 53, 64, 46, 27], ⟨356, true, (27733/250000)⟩⟩, ⟨.polynomial 21, [55, 40, 47, 6, 52, 43, 26], ⟨567, true, (13109/125000)⟩⟩, ⟨.polynomial 22, [8, 6, 60], ⟨25, true, (179337/500000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (179337/500000)⟩, ⟨567, true, (13109/125000)⟩, ⟨356, true, (27733/250000)⟩, ⟨246, true, (68017/500000)⟩, ⟨346, true, (155567/1000000)⟩, ⟨146, true, (19611/100000)⟩, ⟨47, true, (3387/31250)⟩, ⟨56, true, (142181/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [72, 70, 10], ⟨15, true, (153433/500000)⟩⟩, ⟨.polynomial 24, [4, 59, 46], ⟨247, true, (161017/500000)⟩⟩, ⟨.polynomial 25, [6, 10, 47], ⟨347, true, (94311/250000)⟩⟩, ⟨.polynomial 26, [5, 11, 4], ⟨357, true, (344481/1000000)⟩⟩, ⟨.polynomial 27, [54, 12, 46], ⟨136, true, (314677/1000000)⟩⟩, ⟨.polynomial 28, [20], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 29, [5], ⟨13, true, (153433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [47, 10, 81, 16, 6, 69, 56], ⟨156, true, (59137/250000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (59137/250000)⟩, ⟨13, true, (153433/500000)⟩, ⟨123, true, (21567/200000)⟩, ⟨136, true, (314677/1000000)⟩, ⟨357, true, (344481/1000000)⟩, ⟨347, true, (94311/250000)⟩, ⟨247, true, (161017/500000)⟩, ⟨15, true, (153433/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 0,1, false⟩, [47, 69, 15, 17, 46, 40], ⟨16, false, (104869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [45, 13, 83, 25, 81, 5, 56], ⟨567, true, (121303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 20, 80, 82, 84, 58, 15], ⟨467, true, (107529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [2, 53, 80, 81, 87, 60, 59], ⟨457, true, (56359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 23, 71, 10, 78, 67, 26], ⟨378, true, (25063/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [42, 5, 73, 74, 42], ⟨126, false, (254891/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [43, 6, 74, 75, 29, 71, 70], ⟨346, true, (22249/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,1, false⟩, [44, 7, 75, 76, 9, 41], ⟨136, false, (501963/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, false, (501963/1000000)⟩, ⟨346, true, (22249/125000)⟩, ⟨126, false, (254891/500000)⟩, ⟨378, true, (25063/250000)⟩, ⟨457, true, (56359/500000)⟩, ⟨467, true, (107529/1000000)⟩, ⟨567, true, (121303/1000000)⟩, ⟨16, false, (104869/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, false, (501963/1000000)⟩, ⟨346, true, (22249/125000)⟩, ⟨126, false, (254891/500000)⟩, ⟨378, true, (25063/250000)⟩, ⟨457, true, (56359/500000)⟩, ⟨467, true, (107529/1000000)⟩, ⟨567, true, (121303/1000000)⟩, ⟨156, true, (59137/250000)⟩, ⟨13, true, (153433/500000)⟩, ⟨136, true, (314677/1000000)⟩, ⟨347, true, (94311/250000)⟩, ⟨25, true, (179337/500000)⟩, ⟨356, true, (27733/250000)⟩, ⟨246, true, (68017/500000)⟩, ⟨146, true, (19611/100000)⟩, ⟨47, true, (3387/31250)⟩, ⟨56, true, (142181/1000000)⟩, ⟨367, true, (128677/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (2703/25000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 16, 18, 19, 21, 22, 23, 24, 31, 33, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 62, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 85, 87, 88, 90, 92, 93, 95, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [2, 35, 46, 47, 50, 14], ⟨147, true, (162383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [25, 15, 10, 2, 19, 27], ⟨246, false, (17079/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [26, 1, 42, 12, 21, 53, 27], ⟨257, false, (557697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [27, 2, 43, 13, 48, 25], ⟨357, false, (608007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [26, 11, 13, 16, 64, 15, 63], ⟨26, true, (188381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [27, 12, 14, 17, 63, 13], ⟨36, true, (115523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 12, 23, 18, 49, 43, 42], ⟨468, true, (15867/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 42, 24, 47, 15, 61], ⟨17, true, (1696/15625)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (1696/15625)⟩, ⟨468, true, (15867/125000)⟩, ⟨36, true, (115523/500000)⟩, ⟨26, true, (188381/1000000)⟩, ⟨357, false, (608007/1000000)⟩, ⟨257, false, (557697/1000000)⟩, ⟨246, false, (17079/50000)⟩, ⟨147, true, (162383/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [8, 43, 25, 48, 26, 34, 6], ⟨247, false, (29751/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 44, 26, 49, 53, 23], ⟨147, true, (164913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 45, 27, 50, 52, 17], ⟨157, true, (34481/200000)⟩⟩, ⟨.polynomial 30, [6, 67, 24], ⟨24, true, (83483/200000)⟩⟩, ⟨.polynomial 31, [7, 28, 60], ⟨25, true, (211781/500000)⟩⟩, ⟨.polynomial 32, [7, 69, 14], ⟨34, true, (251019/500000)⟩⟩, ⟨.polynomial 33, [29, 6, 4], ⟨14, true, (381841/1000000)⟩⟩, ⟨.polynomial 34, [7, 68, 50], ⟨16, true, (18409/62500)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (18409/62500)⟩, ⟨14, true, (381841/1000000)⟩, ⟨34, true, (251019/500000)⟩, ⟨25, true, (211781/500000)⟩, ⟨24, true, (83483/200000)⟩, ⟨157, true, (34481/200000)⟩, ⟨147, true, (164913/1000000)⟩, ⟨247, false, (29751/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [40, 56, 6], ⟨347, false, (309291/500000)⟩⟩, ⟨.polynomial 36, [22, 10, 51], ⟨478, true, (65493/200000)⟩⟩, ⟨.polynomial 37, [78, 62, 26, 36, 48], ⟨123, true, (14769/125000)⟩⟩, ⟨.polynomial 38, [5, 28, 27, 20, 43], ⟨36, true, (60639/250000)⟩⟩, ⟨.polynomial 8, [1, 63, 72, 64, 41], ⟨234, true, (109463/1000000)⟩⟩, ⟨.polynomial 39, [2, 62, 73, 63, 42], ⟨235, true, (109463/1000000)⟩⟩, ⟨.polynomial 40, [30, 57, 6, 62, 22], ⟨17, true, (1741/15625)⟩⟩, ⟨.polynomial 41, [4, 30, 72, 32, 45], ⟨126, true, (56209/200000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (56209/200000)⟩, ⟨17, true, (1741/15625)⟩, ⟨235, true, (109463/1000000)⟩, ⟨234, true, (109463/1000000)⟩, ⟨36, true, (60639/250000)⟩, ⟨123, true, (14769/125000)⟩, ⟨478, true, (65493/200000)⟩, ⟨347, false, (309291/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [5, 13, 73, 64, 46], ⟨127, true, (24219/250000)⟩⟩, ⟨.polynomial 43, [1, 80, 60, 12, 0, 41, 52], ⟨267, true, (120157/1000000)⟩⟩, ⟨.polynomial 14, [35, 81, 61, 84, 66, 42, 53], ⟨367, true, (17477/125000)⟩⟩, ⟨.polynomial 17, [12, 75, 11, 78, 83, 76, 59], ⟨146, true, (21359/100000)⟩⟩, ⟨.polynomial 44, [16, 37, 41, 36, 84, 9, 52], ⟨26, true, (105011/500000)⟩⟩, ⟨.polynomial 45, [86, 38, 67, 37, 85, 71, 53], ⟨56, true, (84273/500000)⟩⟩, ⟨.polynomial 46, [87, 70, 34, 38, 85, 74, 52], ⟨47, true, (65763/500000)⟩⟩, ⟨.polynomial 47, [87, 71, 36, 39, 0, 40, 55], ⟨67, true, (47367/500000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (47367/500000)⟩, ⟨47, true, (65763/500000)⟩, ⟨56, true, (84273/500000)⟩, ⟨26, true, (105011/500000)⟩, ⟨146, true, (21359/100000)⟩, ⟨367, true, (17477/125000)⟩, ⟨267, true, (120157/1000000)⟩, ⟨127, true, (24219/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (47367/500000)⟩, ⟨47, true, (65763/500000)⟩, ⟨56, true, (84273/500000)⟩, ⟨26, true, (105011/500000)⟩, ⟨146, true, (21359/100000)⟩, ⟨367, true, (17477/125000)⟩, ⟨267, true, (120157/1000000)⟩, ⟨127, true, (24219/250000)⟩, ⟨17, true, (1741/15625)⟩, ⟨235, true, (109463/1000000)⟩, ⟨234, true, (109463/1000000)⟩, ⟨36, true, (60639/250000)⟩, ⟨123, true, (14769/125000)⟩, ⟨478, true, (65493/200000)⟩, ⟨347, false, (309291/500000)⟩, ⟨157, true, (34481/200000)⟩, ⟨247, false, (29751/50000)⟩, ⟨257, false, (557697/1000000)⟩, ⟨346, true, (22249/125000)⟩, ⟨378, true, (25063/250000)⟩, ⟨457, true, (56359/500000)⟩, ⟨467, true, (107529/1000000)⟩, ⟨567, true, (121303/1000000)⟩, ⟨156, true, (59137/250000)⟩, ⟨136, true, (314677/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 21, 23, 29, 33, 35, 36, 37, 38, 39, 41, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [52, 24, 42, 12, 49, 47, 27], ⟨246, true, (8991/62500)⟩⟩, ⟨.polynomial 48, [11, 24, 48, 50, 13, 43, 32], ⟨356, true, (57857/500000)⟩⟩, ⟨.polynomial 49, [15, 0, 21, 44, 48, 24, 16], ⟨568, true, (47283/500000)⟩⟩, ⟨.polynomial 22, [6, 5, 52], ⟨25, true, (29473/62500)⟩⟩, ⟨.polynomial 50, [15, 59, 22], ⟨34, true, (128387/250000)⟩⟩, ⟨.polynomial 23, [59, 13, 20], ⟨15, true, (376829/1000000)⟩⟩, ⟨.polynomial 51, [14, 6, 46], ⟨16, true, (149579/500000)⟩⟩, ⟨.polynomial 52, [56, 13, 29], ⟨257, true, (16723/50000)⟩⟩]
def state9 : List Endpoint := [⟨257, true, (16723/50000)⟩, ⟨16, true, (149579/500000)⟩, ⟨15, true, (376829/1000000)⟩, ⟨34, true, (128387/250000)⟩, ⟨25, true, (29473/62500)⟩, ⟨568, true, (47283/500000)⟩, ⟨356, true, (57857/500000)⟩, ⟨246, true, (8991/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [15, 14, 48], ⟨126, true, (310033/1000000)⟩⟩, ⟨.polynomial 54, [27, 33, 13], ⟨134, true, (706259/1000000)⟩⟩, ⟨.polynomial 25, [28, 15, 31], ⟨347, true, (425337/1000000)⟩⟩, ⟨.polynomial 26, [9, 16, 33], ⟨357, true, (376833/1000000)⟩⟩, ⟨.polynomial 27, [56, 17, 52], ⟨136, true, (40727/125000)⟩⟩, ⟨.polynomial 55, [35, 10, 52], ⟨578, true, (308869/1000000)⟩⟩, ⟨.polynomial 56, [27, 30], ⟨248, true, (136997/1000000)⟩⟩, ⟨.polynomial 57, [1, 32], ⟨258, true, (70243/500000)⟩⟩]
def state10 : List Endpoint := [⟨258, true, (70243/500000)⟩, ⟨248, true, (136997/1000000)⟩, ⟨578, true, (308869/1000000)⟩, ⟨136, true, (40727/125000)⟩, ⟨357, true, (376833/1000000)⟩, ⟨347, true, (425337/1000000)⟩, ⟨134, true, (706259/1000000)⟩, ⟨126, true, (310033/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [10], ⟨13, true, (376829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [55, 16, 72, 20, 11, 67, 60], ⟨156, true, (253213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [56, 17, 73, 21, 72, 10, 38], ⟨567, true, (65773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [56, 68, 21, 22, 2, 31, 46], ⟨136, false, (464607/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 35, 28, 74, 75, 62, 24], ⟨467, true, (13749/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [51, 3, 12, 70, 51], ⟨126, false, (493117/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [52, 4, 13, 71, 32, 70, 12], ⟨346, true, (22597/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,8, true⟩, [40, 4, 29, 72, 8, 64, 36], ⟨468, true, (35619/250000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (35619/250000)⟩, ⟨346, true, (22597/125000)⟩, ⟨126, false, (493117/1000000)⟩, ⟨467, true, (13749/125000)⟩, ⟨136, false, (464607/1000000)⟩, ⟨567, true, (65773/500000)⟩, ⟨156, true, (253213/1000000)⟩, ⟨13, true, (376829/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [2, 64, 30, 31, 76, 67, 66], ⟨457, true, (22639/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [3, 65, 31, 32, 76, 29], ⟨147, true, (86423/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,1, false⟩, [4, 66, 32, 33, 76, 8], ⟨157, true, (180631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [56, 31, 14, 4, 22, 10], ⟨36, true, (268619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [57, 32, 15, 5, 38, 59], ⟨246, false, (155207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [58, 33, 16, 6, 38, 81, 59], ⟨256, false, (47279/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [59, 4, 74, 19, 58, 55], ⟨478, false, (118719/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [58, 13, 18, 29, 89, 27, 88], ⟨26, true, (233723/1000000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (233723/1000000)⟩, ⟨478, false, (118719/200000)⟩, ⟨256, false, (47279/200000)⟩, ⟨246, false, (155207/500000)⟩, ⟨36, true, (268619/1000000)⟩, ⟨157, true, (180631/1000000)⟩, ⟨147, true, (86423/500000)⟩, ⟨457, true, (22639/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [59, 5, 76, 20, 44, 82], ⟨127, true, (19597/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 73, 38, 77, 16, 26], ⟨17, true, (135311/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [14, 74, 39, 78, 44, 65, 5], ⟨247, false, (22633/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [15, 75, 40, 79, 44, 65, 5], ⟨257, false, (264361/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 76, 41, 80, 26, 40], ⟨147, true, (1473/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 77, 42, 81, 82, 19], ⟨157, true, (94801/500000)⟩⟩, ⟨.polynomial 30, [6, 93, 37], ⟨24, true, (470579/1000000)⟩⟩, ⟨.polynomial 31, [7, 41, 88], ⟨25, true, (495269/1000000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (495269/1000000)⟩, ⟨24, true, (470579/1000000)⟩, ⟨157, true, (94801/500000)⟩, ⟨147, true, (1473/8000)⟩, ⟨257, false, (264361/500000)⟩, ⟨247, false, (22633/40000)⟩, ⟨17, true, (135311/1000000)⟩, ⟨127, true, (19597/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (495269/1000000)⟩, ⟨24, true, (470579/1000000)⟩, ⟨157, true, (94801/500000)⟩, ⟨147, true, (1473/8000)⟩, ⟨257, false, (264361/500000)⟩, ⟨247, false, (22633/40000)⟩, ⟨17, true, (135311/1000000)⟩, ⟨127, true, (19597/200000)⟩, ⟨478, false, (118719/200000)⟩, ⟨36, true, (268619/1000000)⟩, ⟨457, true, (22639/200000)⟩, ⟨468, true, (35619/250000)⟩, ⟨346, true, (22597/125000)⟩, ⟨467, true, (13749/125000)⟩, ⟨136, false, (464607/1000000)⟩, ⟨567, true, (65773/500000)⟩, ⟨156, true, (253213/1000000)⟩, ⟨13, true, (376829/1000000)⟩, ⟨258, true, (70243/500000)⟩, ⟨136, true, (40727/125000)⟩, ⟨356, true, (57857/500000)⟩, ⟨246, true, (8991/62500)⟩, ⟨67, true, (47367/500000)⟩, ⟨47, true, (65763/500000)⟩, ⟨56, true, (84273/500000)⟩, ⟨146, true, (21359/100000)⟩, ⟨267, true, (120157/1000000)⟩, ⟨234, true, (109463/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 38, 39, 40, 41, 42, 44, 46, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [9, 55, 12], ⟨34, true, (108479/200000)⟩⟩, ⟨.polynomial 58, [10, 25, 21], ⟨35, true, (552879/1000000)⟩⟩, ⟨.polynomial 33, [25, 8, 5], ⟨14, true, (225481/500000)⟩⟩, ⟨.polynomial 34, [9, 25, 46], ⟨16, true, (64609/200000)⟩⟩, ⟨.polynomial 59, [11, 30, 47], ⟨126, true, (155571/500000)⟩⟩, ⟨.polynomial 60, [17, 24, 30], ⟨134, true, (360091/500000)⟩⟩, ⟨.polynomial 61, [26, 25, 22], ⟨135, true, (694743/1000000)⟩⟩, ⟨.polynomial 36, [20, 18, 49], ⟨478, true, (86367/250000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (86367/250000)⟩, ⟨135, true, (694743/1000000)⟩, ⟨134, true, (360091/500000)⟩, ⟨126, true, (155571/500000)⟩, ⟨16, true, (64609/200000)⟩, ⟨14, true, (225481/500000)⟩, ⟨35, true, (552879/1000000)⟩, ⟨34, true, (108479/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 62, [66, 26, 8, 61, 47], ⟨235, true, (114493/1000000)⟩⟩, ⟨.polynomial 37, [67, 3, 26, 36, 47], ⟨123, true, (130971/1000000)⟩⟩, ⟨.polynomial 38, [9, 29, 27, 22, 42], ⟨36, true, (279343/1000000)⟩⟩, ⟨.polynomial 8, [1, 59, 64, 5, 40], ⟨234, true, (717/6250)⟩⟩, ⟨.polynomial 40, [29, 55, 8, 59, 26], ⟨17, true, (140093/1000000)⟩⟩, ⟨.polynomial 42, [3, 15, 64, 60, 43], ⟨127, true, (6373/62500)⟩⟩, ⟨.polynomial 63, [7, 57, 61, 30, 28], ⟨157, true, (189751/1000000)⟩⟩, ⟨.polynomial 43, [10, 69, 58, 15, 1, 39, 50], ⟨267, true, (17459/125000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (17459/125000)⟩, ⟨157, true, (189751/1000000)⟩, ⟨127, true, (6373/62500)⟩, ⟨17, true, (140093/1000000)⟩, ⟨234, true, (717/6250)⟩, ⟨36, true, (279343/1000000)⟩, ⟨123, true, (130971/1000000)⟩, ⟨235, true, (114493/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [35, 70, 59, 14, 63, 40, 51], ⟨367, true, (9223/62500)⟩⟩, ⟨.polynomial 17, [14, 67, 13, 69, 72, 68, 57], ⟨146, true, (229543/1000000)⟩⟩, ⟨.polynomial 44, [19, 37, 39, 35, 73, 8, 50], ⟨26, true, (25067/100000)⟩⟩, ⟨.polynomial 45, [75, 38, 64, 36, 74, 12, 51], ⟨56, true, (11141/62500)⟩⟩, ⟨.polynomial 46, [76, 67, 30, 37, 74, 14, 50], ⟨47, true, (143507/1000000)⟩⟩, ⟨.polynomial 47, [76, 68, 34, 38, 0, 40, 53], ⟨67, true, (110501/1000000)⟩⟩, ⟨.polynomial 19, [74, 41, 67, 12, 72, 16, 52], ⟨246, true, (37509/250000)⟩⟩, ⟨.polynomial 48, [11, 39, 17, 73, 13, 68, 57], ⟨356, true, (123453/1000000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (123453/1000000)⟩, ⟨246, true, (37509/250000)⟩, ⟨67, true, (110501/1000000)⟩, ⟨47, true, (143507/1000000)⟩, ⟨56, true, (11141/62500)⟩, ⟨26, true, (25067/100000)⟩, ⟨146, true, (229543/1000000)⟩, ⟨367, true, (9223/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [5, 4, 74], ⟨25, true, (260963/500000)⟩⟩, ⟨.polynomial 50, [14, 80, 37], ⟨34, true, (553119/1000000)⟩⟩, ⟨.polynomial 23, [80, 13, 11], ⟨15, true, (105711/250000)⟩⟩, ⟨.polynomial 51, [14, 5, 70], ⟨16, true, (171797/500000)⟩⟩, ⟨.polynomial 24, [5, 12, 41], ⟨247, true, (3997/10000)⟩⟩, ⟨.polynomial 52, [79, 13, 44], ⟨257, true, (182109/500000)⟩⟩, ⟨.polynomial 53, [16, 14, 73], ⟨126, true, (4183/12500)⟩⟩, ⟨.polynomial 54, [43, 50, 13], ⟨134, true, (147227/200000)⟩⟩]
def state17 : List Endpoint := [⟨134, true, (147227/200000)⟩, ⟨126, true, (4183/12500)⟩, ⟨257, true, (182109/500000)⟩, ⟨247, true, (3997/10000)⟩, ⟨16, true, (171797/500000)⟩, ⟨15, true, (105711/250000)⟩, ⟨34, true, (553119/1000000)⟩, ⟨25, true, (260963/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [8, 15, 47], ⟨357, true, (402567/1000000)⟩⟩, ⟨.polynomial 27, [80, 16, 76], ⟨136, true, (5212/15625)⟩⟩, ⟨.polynomial 64, [5, 42], ⟨278, true, (83887/500000)⟩⟩, ⟨.polynomial 56, [27, 40], ⟨248, true, (38597/250000)⟩⟩, ⟨.polynomial 29, [9], ⟨13, true, (105711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [78, 14, 92, 18, 10, 88, 83], ⟨156, true, (265487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [79, 15, 93, 19, 92, 8, 48], ⟨567, true, (34223/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [79, 89, 19, 20, 2, 29, 69], ⟨136, false, (55137/125000)⟩⟩]
def state18 : List Endpoint := [⟨136, false, (55137/125000)⟩, ⟨567, true, (34223/250000)⟩, ⟨156, true, (265487/1000000)⟩, ⟨13, true, (105711/250000)⟩, ⟨248, true, (38597/250000)⟩, ⟨278, true, (83887/500000)⟩, ⟨136, true, (5212/15625)⟩, ⟨357, true, (402567/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨136, false, (55137/125000)⟩, ⟨567, true, (34223/250000)⟩, ⟨156, true, (265487/1000000)⟩, ⟨13, true, (105711/250000)⟩, ⟨248, true, (38597/250000)⟩, ⟨278, true, (83887/500000)⟩, ⟨136, true, (5212/15625)⟩, ⟨357, true, (402567/1000000)⟩, ⟨134, true, (147227/200000)⟩, ⟨126, true, (4183/12500)⟩, ⟨16, true, (171797/500000)⟩, ⟨34, true, (553119/1000000)⟩, ⟨25, true, (260963/500000)⟩, ⟨356, true, (123453/1000000)⟩, ⟨246, true, (37509/250000)⟩, ⟨67, true, (110501/1000000)⟩, ⟨47, true, (143507/1000000)⟩, ⟨56, true, (11141/62500)⟩, ⟨146, true, (229543/1000000)⟩, ⟨367, true, (9223/62500)⟩, ⟨267, true, (17459/125000)⟩, ⟨157, true, (189751/1000000)⟩, ⟨127, true, (6373/62500)⟩, ⟨17, true, (140093/1000000)⟩, ⟨234, true, (717/6250)⟩, ⟨123, true, (130971/1000000)⟩, ⟨235, true, (114493/1000000)⟩, ⟨478, true, (86367/250000)⟩, ⟨257, false, (264361/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 21, 23, 55, 56, 46, 18], ⟨467, true, (1403/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [35, 3, 10, 52, 35], ⟨126, false, (480843/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [36, 4, 11, 53, 26, 52, 10], ⟨346, true, (187077/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,8, true⟩, [31, 4, 23, 54, 7, 48, 30], ⟨468, true, (76651/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [2, 48, 24, 26, 57, 51, 50], ⟨457, true, (114949/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,1, false⟩, [3, 49, 25, 27, 57, 7], ⟨157, true, (95263/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [39, 24, 12, 3, 17, 9], ⟨36, true, (300751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [40, 25, 13, 4, 31, 42], ⟨246, false, (14167/50000)⟩⟩]
def state19 : List Endpoint := [⟨246, false, (14167/50000)⟩, ⟨36, true, (300751/1000000)⟩, ⟨157, true, (95263/500000)⟩, ⟨457, true, (114949/1000000)⟩, ⟨468, true, (76651/500000)⟩, ⟨346, true, (187077/1000000)⟩, ⟨126, false, (480843/1000000)⟩, ⟨467, true, (1403/12500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [41, 26, 14, 5, 34, 61, 42], ⟨256, false, (41793/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [40, 11, 15, 22, 68, 21, 67], ⟨26, true, (64059/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [41, 4, 58, 17, 35, 62], ⟨127, true, (51053/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [11, 55, 30, 59, 14, 21], ⟨17, true, (80797/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [12, 56, 31, 60, 36, 47, 4], ⟨247, false, (542449/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [13, 57, 32, 61, 39, 47, 4], ⟨257, false, (252661/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 58, 33, 62, 22, 32], ⟨147, true, (101801/500000)⟩⟩, ⟨.polynomial 30, [5, 71, 29], ⟨24, true, (62409/125000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (62409/125000)⟩, ⟨147, true, (101801/500000)⟩, ⟨257, false, (252661/500000)⟩, ⟨247, false, (542449/1000000)⟩, ⟨17, true, (80797/500000)⟩, ⟨127, true, (51053/500000)⟩, ⟨26, true, (64059/250000)⟩, ⟨256, false, (41793/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [6, 33, 67], ⟨25, true, (131873/250000)⟩⟩, ⟨.polynomial 58, [10, 34, 30], ⟨35, true, (30123/50000)⟩⟩, ⟨.polynomial 33, [34, 6, 3], ⟨14, true, (508703/1000000)⟩⟩, ⟨.polynomial 34, [7, 34, 63], ⟨16, true, (73019/200000)⟩⟩, ⟨.polynomial 0, [34, 29, 38], ⟨124, true, (714219/1000000)⟩⟩, ⟨.polynomial 59, [10, 41, 65], ⟨126, true, (167389/500000)⟩⟩, ⟨.polynomial 60, [19, 28, 40], ⟨134, true, (187547/250000)⟩⟩, ⟨.polynomial 61, [36, 29, 25], ⟨135, true, (180627/250000)⟩⟩]
def state21 : List Endpoint := [⟨135, true, (180627/250000)⟩, ⟨134, true, (187547/250000)⟩, ⟨126, true, (167389/500000)⟩, ⟨124, true, (714219/1000000)⟩, ⟨16, true, (73019/200000)⟩, ⟨14, true, (508703/1000000)⟩, ⟨35, true, (30123/50000)⟩, ⟨25, true, (131873/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [23, 20, 67], ⟨478, true, (179271/500000)⟩⟩, ⟨.polynomial 65, [84, 29, 9, 79, 65], ⟨234, true, (58859/500000)⟩⟩, ⟨.polynomial 37, [85, 3, 29, 0, 65], ⟨123, true, (36167/250000)⟩⟩, ⟨.polynomial 8, [0, 76, 81, 4, 57], ⟨234, true, (120611/1000000)⟩⟩, ⟨.polynomial 40, [31, 72, 8, 76, 28], ⟨17, true, (166127/1000000)⟩⟩, ⟨.polynomial 66, [2, 14, 8, 77, 62], ⟨127, true, (109387/1000000)⟩⟩, ⟨.polynomial 67, [7, 74, 78, 48, 30], ⟨147, true, (51641/250000)⟩⟩, ⟨.polynomial 63, [7, 75, 79, 33, 31], ⟨157, true, (208307/1000000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (208307/1000000)⟩, ⟨147, true, (51641/250000)⟩, ⟨127, true, (109387/1000000)⟩, ⟨17, true, (166127/1000000)⟩, ⟨234, true, (120611/1000000)⟩, ⟨123, true, (36167/250000)⟩, ⟨234, true, (58859/500000)⟩, ⟨478, true, (179271/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨157, true, (208307/1000000)⟩, ⟨147, true, (51641/250000)⟩, ⟨127, true, (109387/1000000)⟩, ⟨17, true, (166127/1000000)⟩, ⟨234, true, (120611/1000000)⟩, ⟨123, true, (36167/250000)⟩, ⟨478, true, (179271/500000)⟩, ⟨135, true, (180627/250000)⟩, ⟨134, true, (187547/250000)⟩, ⟨126, true, (167389/500000)⟩, ⟨16, true, (73019/200000)⟩, ⟨14, true, (508703/1000000)⟩, ⟨35, true, (30123/50000)⟩, ⟨25, true, (131873/250000)⟩, ⟨24, true, (62409/125000)⟩, ⟨257, false, (252661/500000)⟩, ⟨247, false, (542449/1000000)⟩, ⟨457, true, (114949/1000000)⟩, ⟨346, true, (187077/1000000)⟩, ⟨126, false, (480843/1000000)⟩, ⟨467, true, (1403/12500)⟩, ⟨567, true, (34223/250000)⟩, ⟨156, true, (265487/1000000)⟩, ⟨13, true, (105711/250000)⟩, ⟨248, true, (38597/250000)⟩, ⟨278, true, (83887/500000)⟩, ⟨136, true, (5212/15625)⟩, ⟨246, true, (37509/250000)⟩, ⟨56, true, (11141/62500)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 46, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [9, 54, 43, 13, 2, 28, 36], ⟨267, true, (151047/1000000)⟩⟩, ⟨.polynomial 14, [27, 55, 44, 13, 48, 29, 37], ⟨367, true, (31403/200000)⟩⟩, ⟨.polynomial 17, [13, 52, 12, 54, 57, 53, 42], ⟨146, true, (247117/1000000)⟩⟩, ⟨.polynomial 44, [17, 29, 30, 26, 58, 8, 36], ⟨26, true, (277739/1000000)⟩⟩, ⟨.polynomial 45, [60, 30, 49, 27, 59, 11, 37], ⟨56, true, (9381/50000)⟩⟩, ⟨.polynomial 46, [61, 52, 22, 28, 59, 13, 36], ⟨47, true, (153479/1000000)⟩⟩, ⟨.polynomial 47, [61, 53, 26, 29, 0, 32, 39], ⟨67, true, (15303/125000)⟩⟩, ⟨.polynomial 19, [59, 33, 52, 12, 57, 15, 38], ⟨246, true, (78047/500000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (78047/500000)⟩, ⟨67, true, (15303/125000)⟩, ⟨47, true, (153479/1000000)⟩, ⟨56, true, (9381/50000)⟩, ⟨26, true, (277739/1000000)⟩, ⟨146, true, (247117/1000000)⟩, ⟨367, true, (31403/200000)⟩, ⟨267, true, (151047/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [12, 30, 16, 58, 13, 53, 43], ⟨356, true, (3287/25000)⟩⟩, ⟨.polynomial 68, [15, 59, 34, 54, 33, 30, 25], ⟨568, true, (25839/200000)⟩⟩, ⟨.polynomial 22, [6, 5, 60], ⟨25, true, (558359/1000000)⟩⟩, ⟨.polynomial 22, [51, 6, 61], ⟨26, false, (20469/50000)⟩⟩, ⟨.polynomial 69, [8, 22, 31], ⟨12, true, (161991/1000000)⟩⟩, ⟨.polynomial 23, [67, 16, 13], ⟨15, true, (233717/500000)⟩⟩, ⟨.polynomial 51, [17, 7, 57], ⟨16, true, (381551/1000000)⟩⟩, ⟨.polynomial 70, [7, 24, 12], ⟨124, true, (737989/1000000)⟩⟩]
def state24 : List Endpoint := [⟨124, true, (737989/1000000)⟩, ⟨16, true, (381551/1000000)⟩, ⟨15, true, (233717/500000)⟩, ⟨12, true, (161991/1000000)⟩, ⟨26, false, (20469/50000)⟩, ⟨25, true, (558359/1000000)⟩, ⟨568, true, (25839/200000)⟩, ⟨356, true, (3287/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [8, 15, 36], ⟨247, true, (419381/1000000)⟩⟩, ⟨.polynomial 52, [67, 16, 38], ⟨257, true, (380939/1000000)⟩⟩, ⟨.polynomial 53, [20, 17, 61], ⟨126, true, (176717/500000)⟩⟩, ⟨.polynomial 54, [37, 45, 16], ⟨134, true, (383881/500000)⟩⟩, ⟨.polynomial 25, [38, 18, 40], ⟨347, true, (114083/250000)⟩⟩, ⟨.polynomial 27, [68, 19, 64], ⟨136, true, (68603/200000)⟩⟩, ⟨.polynomial 55, [43, 12, 64], ⟨578, true, (359087/1000000)⟩⟩, ⟨.polynomial 56, [29, 39], ⟨248, true, (168423/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (168423/1000000)⟩, ⟨578, true, (359087/1000000)⟩, ⟨136, true, (68603/200000)⟩, ⟨347, true, (114083/250000)⟩, ⟨134, true, (383881/500000)⟩, ⟨126, true, (176717/500000)⟩, ⟨257, true, (380939/1000000)⟩, ⟨247, true, (419381/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [1, 39], ⟨258, true, (11357/62500)⟩⟩, ⟨.polynomial 29, [11], ⟨13, true, (233717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [67, 18, 81, 22, 12, 77, 72], ⟨156, true, (278203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [68, 19, 82, 23, 81, 9, 44], ⟨567, true, (35161/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,3, true⟩, [68, 78, 23, 24, 85, 66], ⟨36, false, (24737/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [69, 79, 24, 25, 3, 34, 60], ⟨136, false, (417689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [67, 31, 33, 24, 87, 34, 35], ⟨237, true, (54811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 31, 34, 85, 86, 76, 28], ⟨467, true, (28679/250000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (28679/250000)⟩, ⟨237, true, (54811/500000)⟩, ⟨136, false, (417689/1000000)⟩, ⟨36, false, (24737/50000)⟩, ⟨567, true, (35161/250000)⟩, ⟨156, true, (278203/1000000)⟩, ⟨13, true, (233717/500000)⟩, ⟨258, true, (11357/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨467, true, (28679/250000)⟩, ⟨237, true, (54811/500000)⟩, ⟨136, false, (417689/1000000)⟩, ⟨36, false, (24737/50000)⟩, ⟨567, true, (35161/250000)⟩, ⟨156, true, (278203/1000000)⟩, ⟨13, true, (233717/500000)⟩, ⟨258, true, (11357/62500)⟩, ⟨248, true, (168423/1000000)⟩, ⟨136, true, (68603/200000)⟩, ⟨347, true, (114083/250000)⟩, ⟨134, true, (383881/500000)⟩, ⟨126, true, (176717/500000)⟩, ⟨247, true, (419381/1000000)⟩, ⟨124, true, (737989/1000000)⟩, ⟨16, true, (381551/1000000)⟩, ⟨12, true, (161991/1000000)⟩, ⟨26, false, (20469/50000)⟩, ⟨25, true, (558359/1000000)⟩, ⟨356, true, (3287/25000)⟩, ⟨246, true, (78047/500000)⟩, ⟨67, true, (15303/125000)⟩, ⟨47, true, (153479/1000000)⟩, ⟨56, true, (9381/50000)⟩, ⟨146, true, (247117/1000000)⟩, ⟨367, true, (31403/200000)⟩, ⟨267, true, (151047/1000000)⟩, ⟨147, true, (51641/250000)⟩, ⟨234, true, (120611/1000000)⟩, ⟨123, true, (36167/250000)⟩, ⟨478, true, (179271/500000)⟩, ⟨257, false, (252661/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (28402332821/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 36, 37, 38, 47, 61, 62, 63, 64, 65, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 5, 12, 50, 28, 49, 11], ⟨346, true, (3024/15625)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,8, true⟩, [32, 5, 27, 51, 9, 45, 31], ⟨468, true, (81431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [38, 26, 11, 1, 38], ⟨146, false, (42493/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [39, 27, 12, 2, 38, 35], ⟨468, false, (6893/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 31, 51, 14, 33, 18], ⟨127, true, (56199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [39, 10, 14, 24, 60, 23, 21], ⟨26, true, (142733/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 49, 31, 53, 12, 21], ⟨17, true, (189029/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 50, 32, 54, 18, 31], ⟨147, true, (112983/500000)⟩⟩]
def state27 : List Endpoint := [⟨147, true, (112983/500000)⟩, ⟨17, true, (189029/1000000)⟩, ⟨26, true, (142733/500000)⟩, ⟨127, true, (56199/500000)⟩, ⟨468, false, (6893/20000)⟩, ⟨146, false, (42493/125000)⟩, ⟨468, true, (81431/500000)⟩, ⟨346, true, (3024/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [10, 51, 33, 55, 43, 40, 4], ⟨478, false, (71539/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [0, 51, 7, 9, 37, 10, 61], ⟨236, true, (12777/125000)⟩⟩, ⟨.polynomial 30, [4, 64, 30], ⟨24, true, (3341/6250)⟩⟩, ⟨.polynomial 31, [5, 34, 61], ⟨25, true, (283043/500000)⟩⟩, ⟨.polynomial 33, [34, 5, 4], ⟨14, true, (284237/500000)⟩⟩, ⟨.polynomial 34, [6, 34, 56], ⟨16, true, (404453/1000000)⟩⟩, ⟨.polynomial 71, [27, 9, 6], ⟨124, true, (151549/200000)⟩⟩, ⟨.polynomial 1, [65, 27, 20], ⟨125, true, (724637/1000000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (724637/1000000)⟩, ⟨124, true, (151549/200000)⟩, ⟨16, true, (404453/1000000)⟩, ⟨14, true, (284237/500000)⟩, ⟨25, true, (283043/500000)⟩, ⟨24, true, (3341/6250)⟩, ⟨236, true, (12777/125000)⟩, ⟨478, false, (71539/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 72, [66, 42, 20], ⟨257, true, (384691/1000000)⟩⟩, ⟨.polynomial 59, [12, 43, 60], ⟨126, true, (71289/200000)⟩⟩, ⟨.polynomial 60, [17, 27, 42], ⟨134, true, (195917/250000)⟩⟩, ⟨.polynomial 61, [38, 28, 24], ⟨135, true, (376349/500000)⟩⟩, ⟨.polynomial 62, [75, 27, 8, 72, 59], ⟨235, true, (134671/1000000)⟩⟩, ⟨.polynomial 73, [76, 30, 27, 11, 24], ⟨123, true, (161053/1000000)⟩⟩, ⟨.polynomial 8, [0, 70, 74, 3, 55], ⟨234, true, (127331/1000000)⟩⟩, ⟨.polynomial 74, [10, 68, 77, 69, 20], ⟨45, true, (47327/250000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (47327/250000)⟩, ⟨234, true, (127331/1000000)⟩, ⟨123, true, (161053/1000000)⟩, ⟨235, true, (134671/1000000)⟩, ⟨135, true, (376349/500000)⟩, ⟨134, true, (195917/250000)⟩, ⟨126, true, (71289/200000)⟩, ⟨257, true, (384691/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨45, true, (47327/250000)⟩, ⟨234, true, (127331/1000000)⟩, ⟨123, true, (161053/1000000)⟩, ⟨235, true, (134671/1000000)⟩, ⟨135, true, (376349/500000)⟩, ⟨134, true, (195917/250000)⟩, ⟨126, true, (71289/200000)⟩, ⟨257, true, (384691/1000000)⟩, ⟨125, true, (724637/1000000)⟩, ⟨124, true, (151549/200000)⟩, ⟨16, true, (404453/1000000)⟩, ⟨14, true, (284237/500000)⟩, ⟨25, true, (283043/500000)⟩, ⟨24, true, (3341/6250)⟩, ⟨147, true, (112983/500000)⟩, ⟨146, false, (42493/125000)⟩, ⟨346, true, (3024/15625)⟩, ⟨467, true, (28679/250000)⟩, ⟨136, false, (417689/1000000)⟩, ⟨13, true, (233717/500000)⟩, ⟨136, true, (68603/200000)⟩, ⟨26, false, (20469/50000)⟩, ⟨246, true, (78047/500000)⟩, ⟨56, true, (9381/50000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨15, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 21, 23, 24, 26, 30, 33, 41, 44, 47, 58, 60, 61, 62, 64, 65, 67, 69, 70, 71, 73, 74, 75, 77, 78] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [19, 30, 10, 33, 18], ⟨17, true, (12133/62500)⟩⟩, ⟨.polynomial 66, [3, 15, 10, 34, 26], ⟨127, true, (381/3125)⟩⟩, ⟨.polynomial 75, [18, 32, 22, 19, 17], ⟨367, true, (84349/500000)⟩⟩, ⟨.polynomial 43, [9, 40, 33, 15, 1, 26, 30], ⟨267, true, (82327/500000)⟩⟩, ⟨.polynomial 17, [15, 39, 14, 40, 42, 12, 32], ⟨146, true, (67117/250000)⟩⟩, ⟨.polynomial 18, [10, 40, 0, 8, 25, 41, 31], ⟨346, true, (19557/100000)⟩⟩, ⟨.polynomial 44, [19, 26, 28, 25, 44, 8, 31], ⟨26, true, (77383/250000)⟩⟩, ⟨.polynomial 45, [7, 27, 38, 26, 45, 11, 32], ⟨56, true, (203547/1000000)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (203547/1000000)⟩, ⟨26, true, (77383/250000)⟩, ⟨346, true, (19557/100000)⟩, ⟨146, true, (67117/250000)⟩, ⟨267, true, (82327/500000)⟩, ⟨367, true, (84349/500000)⟩, ⟨127, true, (381/3125)⟩, ⟨17, true, (12133/62500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [44, 28, 39, 10, 43, 13, 32], ⟨246, true, (163117/1000000)⟩⟩, ⟨.polynomial 76, [21, 39, 44, 8, 1, 7, 30], ⟨157, true, (233319/1000000)⟩⟩, ⟨.polynomial 23, [47, 9, 0], ⟨15, true, (520447/1000000)⟩⟩, ⟨.polynomial 77, [18, 9, 1], ⟨125, true, (73993/100000)⟩⟩, ⟨.polynomial 53, [10, 8, 42], ⟨126, true, (189787/500000)⟩⟩, ⟨.polynomial 54, [7, 33, 8], ⟨134, true, (807053/1000000)⟩⟩, ⟨.polynomial 27, [47, 11, 44], ⟨136, true, (177349/500000)⟩⟩, ⟨.polynomial 29, [4], ⟨13, true, (520447/1000000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (520447/1000000)⟩, ⟨136, true, (177349/500000)⟩, ⟨134, true, (807053/1000000)⟩, ⟨126, true, (189787/500000)⟩, ⟨125, true, (73993/100000)⟩, ⟨15, true, (520447/1000000)⟩, ⟨157, true, (233319/1000000)⟩, ⟨246, true, (163117/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [45, 7, 54, 9, 5, 4, 48], ⟨156, true, (150213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,1, false⟩, [45, 52, 9, 10, 1, 19, 41], ⟨136, false, (382139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 8, 17, 55, 56, 49, 13], ⟨467, true, (4709/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [45, 2, 6, 54, 20, 53, 5], ⟨346, true, (200613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [45, 15, 5, 0, 45], ⟨146, false, (10037/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,6, false⟩, [3, 51, 18, 54, 1, 0], ⟨467, false, (116031/1000000)⟩⟩]
def state32 : List Endpoint := [⟨467, false, (116031/1000000)⟩, ⟨146, false, (10037/31250)⟩, ⟨346, true, (200613/1000000)⟩, ⟨467, true, (4709/40000)⟩, ⟨136, false, (382139/1000000)⟩, ⟨156, true, (150213/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 3) (u := 0) (low := (4709/40000)) (high := (116031/1000000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppp
