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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpm

/-! The scalar contradiction of the RE/HA route Rmmmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppp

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

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2096417367547/34512500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-897643299859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9656637/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((239773694011/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (5,7,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht4 (by rfl)
  let tb16 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6582772851/7875125000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6582772851/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6582772851/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (1,[156, 234]), (-1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (-1,[(0,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 7 2 3 4 5
def clause : Clause := [[(-1,[234, 57]), (-1,[345, 27]), (1,[245, 37]), (-1,[235, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(-1,[25, 67]), (-1,[26, 57]), (1,[27, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 0 3 4 6
def clause : Clause := [[(-1,[34, 167]), (-1,[346, 17]), (-1,[46, 137]), (1,[36, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,4,6,8⟩
def clause : Clause := [[(-1,[45, 568]), (-1,[56, 458]), (1,[58, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(1,[27, 567]), (-1,[57, 267]), (-1,[67, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 4 5 6 8
def clause : Clause := [[(1,[456, 78]), (-1,[568, 47]), (-1,[468, 57]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(1,[36, 567]), (-1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    signed_clause hs C90.terms (by simpa [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [0, 18], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [14, 54, 32], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [15, 54, 32], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [4, 38, 31], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [4, 35, 32], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [65, 59, 63, 61, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [66, 42, 0, 52, 20], ⟨123, true, (112617/1000000)⟩⟩, ⟨.polynomial 7, [67, 36, 63, 52, 13], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨123, true, (112617/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨146, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩, ⟨567, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 36, 2, 39, 8], ⟨36, true, (58041/250000)⟩⟩, ⟨.polynomial 8, [7, 9, 3, 40, 65], ⟨136, false, (622943/1000000)⟩⟩, ⟨.polynomial 9, [47, 38, 46, 41, 10], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [54, 0, 53, 47, 18], ⟨146, true, (189349/1000000)⟩⟩, ⟨.polynomial 11, [66, 43, 65, 44, 25], ⟨156, true, (230777/1000000)⟩⟩, ⟨.polynomial 12, [66, 42, 64, 44, 26], ⟨568, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [50, 32, 41, 2, 4], ⟨147, true, (32969/250000)⟩⟩, ⟨.polynomial 14, [68, 32, 62, 1, 14], ⟨68, true, (128497/1000000)⟩⟩]
def state1 : List Endpoint := [⟨68, true, (128497/1000000)⟩, ⟨147, true, (32969/250000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨156, true, (230777/1000000)⟩, ⟨146, true, (189349/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨136, false, (622943/1000000)⟩, ⟨36, true, (58041/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [58, 44, 56, 5, 12], ⟨236, true, (14237/125000)⟩⟩, ⟨.polynomial 16, [72, 47, 69, 51, 14], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [10, 41, 69, 51, 28], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [6, 79, 47, 78, 50, 77, 19], ⟨26, true, (123163/1000000)⟩⟩, ⟨.polynomial 19, [52, 67, 48, 72, 51, 69, 15], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 20, [53, 63, 49, 65, 52, 64, 28], ⟨156, true, (123297/500000)⟩⟩, ⟨.polynomial 20, [54, 64, 50, 66, 53, 65, 17], ⟨234, true, (161299/500000)⟩⟩, ⟨.polynomial 21, [66, 54, 63, 60, 65, 55, 29], ⟨146, true, (197551/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (197551/1000000)⟩, ⟨234, true, (161299/500000)⟩, ⟨156, true, (123297/500000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨236, true, (14237/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [68, 52, 48, 17, 66, 56, 25], ⟨256, true, (140867/1000000)⟩⟩, ⟨.polynomial 23, [85, 49, 81, 67, 84, 14, 31], ⟨46, true, (139051/1000000)⟩⟩, ⟨.polynomial 24, [82, 44, 57, 75, 79, 53, 24], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 25, [83, 44, 8, 74, 19, 46, 35], ⟨367, true, (47159/500000)⟩⟩, ⟨.polynomial 26, [65, 46, 53, 0, 60, 50, 29], ⟨567, true, (100031/1000000)⟩⟩, ⟨.polynomial 27, [42, 20, 60], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 28, [43, 9, 82], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 29, [86, 83, 13], ⟨45, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨46, true, (139051/1000000)⟩, ⟨256, true, (140867/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [6, 16, 53], ⟨48, true, (90137/250000)⟩⟩, ⟨.polynomial 31, [85, 80, 4], ⟨56, true, (286031/1000000)⟩⟩, ⟨.polynomial 32, [17, 9, 65], ⟨235, true, (347763/1000000)⟩⟩, ⟨.polynomial 33, [76, 74, 8], ⟨125, true, (382509/1000000)⟩⟩, ⟨.polynomial 34, [25, 8, 58], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 35, [37, 68, 15], ⟨136, false, (536901/1000000)⟩⟩, ⟨.polynomial 36, [69, 10, 9], ⟨357, true, (287349/1000000)⟩⟩, ⟨.polynomial 37, [66, 11, 57], ⟨136, true, (140159/500000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (140159/500000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨136, false, (536901/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨125, true, (382509/1000000)⟩, ⟨235, true, (347763/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨48, true, (90137/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [90, 2], ⟨13, true, (33143/250000)⟩⟩, ⟨.polynomial 39, [91, 11], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 40, [19], ⟨123, true, (161299/500000)⟩⟩, ⟨.polynomial 41, [79], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 42, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [58, 76, 11, 36, 57, 54], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [59, 77, 12, 37, 5, 46], ⟨136, false, (483397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 78, 13, 38, 14, 80, 70], ⟨468, true, (30347/250000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (30347/250000)⟩, ⟨136, false, (483397/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (161299/500000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨13, true, (33143/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨468, true, (30347/250000)⟩, ⟨136, false, (483397/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (161299/500000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨13, true, (33143/250000)⟩, ⟨136, true, (140159/500000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨125, true, (382509/1000000)⟩, ⟨235, true, (347763/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨46, true, (139051/1000000)⟩, ⟨256, true, (140867/1000000)⟩, ⟨146, true, (197551/1000000)⟩, ⟨234, true, (161299/500000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨68, true, (128497/1000000)⟩, ⟨147, true, (32969/250000)⟩, ⟨346, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 37, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 64, 65, 66, 68, 71, 72, 73, 74, 75, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 100, 103, 104, 105, 106, 107, 108] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [37, 25, 62, 65, 22, 57, 55], ⟨267, true, (24251/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [37, 1, 25, 18, 71, 21, 60], ⟨236, true, (6609/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 43, 62, 64, 15, 47, 46], ⟨457, true, (32171/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 29, 60, 1, 72, 69, 16], ⟨56, true, (339453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 30, 61, 2, 71, 25, 69], ⟨67, true, (21517/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 31, 62, 3, 16, 54, 50], ⟨156, true, (12411/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 32, 63, 4, 62, 15, 3], ⟨567, true, (31883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,9, false⟩, [40, 55, 25, 5, 39, 36], ⟨269, false, (659989/1000000)⟩⟩]
def state6 : List Endpoint := [⟨269, false, (659989/1000000)⟩, ⟨567, true, (31883/250000)⟩, ⟨156, true, (12411/50000)⟩, ⟨67, true, (21517/200000)⟩, ⟨56, true, (339453/1000000)⟩, ⟨457, true, (32171/250000)⟩, ⟨236, true, (6609/50000)⟩, ⟨267, true, (24251/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 24, 62, 64, 65, 52, 27], ⟨467, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [1, 48, 62, 8, 77, 72, 70], ⟨17, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [38, 29, 18, 36, 13, 14], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [39, 36, 58, 21, 14, 15], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [39, 6, 20, 60, 82, 81, 80], ⟨26, true, (76243/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [40, 7, 21, 61, 79, 20], ⟨36, true, (236019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [41, 8, 22, 62, 52, 20], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [42, 9, 23, 63, 27, 20], ⟨236, true, (145449/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (145449/1000000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (236019/1000000)⟩, ⟨26, true, (76243/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨467, true, (52383/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [43, 10, 24, 64, 68, 67], ⟨346, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [44, 11, 25, 65, 44], ⟨156, false, (503177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 34, 65, 27, 88, 87, 86], ⟨27, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [33, 12, 34, 67, 69, 62, 61], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [21, 61, 35, 67, 25, 75], ⟨127, true, (5787/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [22, 62, 36, 68, 72, 40], ⟨147, true, (42881/250000)⟩⟩, ⟨.polynomial 43, [17, 37], ⟨35, true, (708753/1000000)⟩⟩, ⟨.polynomial 44, [18, 63], ⟨58, true, (141487/200000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (141487/200000)⟩, ⟨35, true, (708753/1000000)⟩, ⟨147, true, (42881/250000)⟩, ⟨127, true, (5787/50000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨27, true, (22547/200000)⟩, ⟨156, false, (503177/1000000)⟩, ⟨346, true, (22627/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨58, true, (141487/200000)⟩, ⟨35, true, (708753/1000000)⟩, ⟨147, true, (42881/250000)⟩, ⟨127, true, (5787/50000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨27, true, (22547/200000)⟩, ⟨156, false, (503177/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨236, true, (145449/1000000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (236019/1000000)⟩, ⟨26, true, (76243/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (119209/1000000)⟩, ⟨467, true, (52383/500000)⟩, ⟨567, true, (31883/250000)⟩, ⟨67, true, (21517/200000)⟩, ⟨56, true, (339453/1000000)⟩, ⟨457, true, (32171/250000)⟩, ⟨267, true, (24251/200000)⟩, ⟨136, false, (483397/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨123, true, (161299/500000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨46, true, (139051/1000000)⟩, ⟨256, true, (140867/1000000)⟩, ⟨146, true, (197551/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 26, 29, 30, 32, 41, 42, 43, 47, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 74, 76, 80, 81, 82, 83, 88, 89, 92, 94] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [15, 41], ⟨134, true, (88077/125000)⟩⟩, ⟨.polynomial 0, [17, 42], ⟨135, true, (363691/500000)⟩⟩, ⟨.polynomial 46, [7, 56, 52], ⟨25, true, (59747/200000)⟩⟩, ⟨.polynomial 47, [13, 29, 10], ⟨34, true, (97641/200000)⟩⟩, ⟨.polynomial 1, [43, 22, 51], ⟨36, false, (222021/500000)⟩⟩, ⟨.polynomial 48, [60, 59, 24], ⟨45, true, (78671/250000)⟩⟩, ⟨.polynomial 49, [61, 20, 8], ⟨14, true, (383733/1000000)⟩⟩, ⟨.polynomial 50, [21, 24, 48], ⟨16, true, (159897/500000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (159897/500000)⟩, ⟨14, true, (383733/1000000)⟩, ⟨45, true, (78671/250000)⟩, ⟨36, false, (222021/500000)⟩, ⟨34, true, (97641/200000)⟩, ⟨25, true, (59747/200000)⟩, ⟨135, true, (363691/500000)⟩, ⟨134, true, (88077/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [16, 35, 55], ⟨235, true, (94829/250000)⟩⟩, ⟨.polynomial 52, [12, 29, 50], ⟨126, true, (65999/200000)⟩⟩, ⟨.polynomial 53, [25, 14, 50], ⟨478, true, (64047/200000)⟩⟩, ⟨.polynomial 7, [68, 40, 12, 64, 45], ⟨38, true, (19921/200000)⟩⟩, ⟨.polynomial 54, [3, 37, 35, 59, 42], ⟨236, true, (7777/50000)⟩⟩, ⟨.polynomial 9, [62, 38, 12, 60, 43], ⟨346, true, (57131/500000)⟩⟩, ⟨.polynomial 55, [11, 63, 8, 5, 53], ⟨245, true, (89139/500000)⟩⟩, ⟨.polynomial 11, [39, 62, 33, 13, 54], ⟨156, true, (295353/1000000)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (295353/1000000)⟩, ⟨245, true, (89139/500000)⟩, ⟨346, true, (57131/500000)⟩, ⟨236, true, (7777/50000)⟩, ⟨38, true, (19921/200000)⟩, ⟨478, true, (64047/200000)⟩, ⟨126, true, (65999/200000)⟩, ⟨235, true, (94829/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [34, 45, 16, 63, 55], ⟨568, true, (112907/1000000)⟩⟩, ⟨.polynomial 56, [73, 16, 10, 40, 50], ⟨13, true, (215997/1000000)⟩⟩, ⟨.polynomial 57, [41, 59, 8, 64, 39], ⟨127, true, (125551/1000000)⟩⟩, ⟨.polynomial 13, [18, 60, 65, 47, 40], ⟨147, true, (86783/500000)⟩⟩, ⟨.polynomial 58, [18, 61, 66, 4, 41], ⟨157, true, (98381/500000)⟩⟩, ⟨.polynomial 59, [39, 46, 13, 68, 27], ⟨36, true, (124107/500000)⟩⟩, ⟨.polynomial 60, [77, 1, 76, 2, 34], ⟨17, true, (125909/1000000)⟩⟩, ⟨.polynomial 17, [11, 65, 23, 71, 60], ⟨358, true, (3987/40000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (3987/40000)⟩, ⟨17, true, (125909/1000000)⟩, ⟨36, true, (124107/500000)⟩, ⟨157, true, (98381/500000)⟩, ⟨147, true, (86783/500000)⟩, ⟨127, true, (125551/1000000)⟩, ⟨13, true, (215997/1000000)⟩, ⟨568, true, (112907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [49, 79, 65, 20, 70, 50, 62], ⟨367, true, (28023/250000)⟩⟩, ⟨.polynomial 19, [23, 42, 50, 79, 72, 2, 31], ⟨37, true, (230603/1000000)⟩⟩, ⟨.polynomial 21, [78, 73, 16, 75, 77, 24, 60], ⟨146, true, (105019/500000)⟩⟩, ⟨.polynomial 22, [12, 52, 70, 50, 78, 25, 58], ⟨256, true, (21053/125000)⟩⟩, ⟨.polynomial 23, [85, 71, 29, 79, 25, 14, 62], ⟨46, true, (72177/500000)⟩⟩, ⟨.polynomial 62, [23, 70, 83, 2, 84, 13, 51], ⟨457, true, (64637/500000)⟩⟩, ⟨.polynomial 24, [31, 71, 77, 7, 48, 76, 25], ⟨157, true, (122953/500000)⟩⟩, ⟨.polynomial 63, [25, 71, 85, 35, 86, 14, 43], ⟨68, true, (187017/1000000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (187017/1000000)⟩, ⟨157, true, (122953/500000)⟩, ⟨457, true, (64637/500000)⟩, ⟨46, true, (72177/500000)⟩, ⟨256, true, (21053/125000)⟩, ⟨146, true, (105019/500000)⟩, ⟨37, true, (230603/1000000)⟩, ⟨367, true, (28023/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [3, 41, 45], ⟨45, false, (55331/100000)⟩⟩, ⟨.polynomial 29, [88, 87, 3], ⟨45, true, (157637/500000)⟩⟩, ⟨.polynomial 65, [89, 11, 14], ⟨14, true, (15699/40000)⟩⟩, ⟨.polynomial 66, [22, 86, 21], ⟨234, true, (181401/500000)⟩⟩, ⟨.polynomial 32, [23, 8, 83], ⟨235, true, (104241/250000)⟩⟩, ⟨.polynomial 67, [18, 57, 78], ⟨126, true, (169903/500000)⟩⟩, ⟨.polynomial 68, [68, 84, 7], ⟨357, false, (537589/1000000)⟩⟩, ⟨.polynomial 36, [86, 14, 55], ⟨357, true, (20789/62500)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (20789/62500)⟩, ⟨357, false, (537589/1000000)⟩, ⟨126, true, (169903/500000)⟩, ⟨235, true, (104241/250000)⟩, ⟨234, true, (181401/500000)⟩, ⟨14, true, (15699/40000)⟩, ⟨45, true, (157637/500000)⟩, ⟨45, false, (55331/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨357, true, (20789/62500)⟩, ⟨357, false, (537589/1000000)⟩, ⟨126, true, (169903/500000)⟩, ⟨235, true, (104241/250000)⟩, ⟨234, true, (181401/500000)⟩, ⟨14, true, (15699/40000)⟩, ⟨45, true, (157637/500000)⟩, ⟨45, false, (55331/100000)⟩, ⟨68, true, (187017/1000000)⟩, ⟨157, true, (122953/500000)⟩, ⟨46, true, (72177/500000)⟩, ⟨256, true, (21053/125000)⟩, ⟨146, true, (105019/500000)⟩, ⟨37, true, (230603/1000000)⟩, ⟨367, true, (28023/250000)⟩, ⟨358, true, (3987/40000)⟩, ⟨17, true, (125909/1000000)⟩, ⟨36, true, (124107/500000)⟩, ⟨147, true, (86783/500000)⟩, ⟨127, true, (125551/1000000)⟩, ⟨13, true, (215997/1000000)⟩, ⟨346, true, (57131/500000)⟩, ⟨38, true, (19921/200000)⟩, ⟨478, true, (64047/200000)⟩, ⟨25, true, (59747/200000)⟩, ⟨135, true, (363691/500000)⟩, ⟨134, true, (88077/125000)⟩, ⟨58, true, (141487/200000)⟩, ⟨35, true, (708753/1000000)⟩, ⟨27, true, (22547/200000)⟩, ⟨26, true, (76243/500000)⟩, ⟨67, true, (21517/200000)⟩, ⟨56, true, (339453/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 28, 29, 37, 38, 39, 40, 41, 45, 51, 57, 58, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [50, 14, 45], ⟨136, true, (74523/250000)⟩⟩, ⟨.polynomial 69, [6, 8], ⟨15, true, (180197/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨123, true, (181401/500000)⟩⟩, ⟨.polynomial 41, [29], ⟨145, false, (36923/125000)⟩⟩, ⟨.polynomial 42, [29], ⟨345, false, (136309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [48, 56, 37, 22, 25, 39], ⟨136, false, (421123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [49, 57, 38, 23, 4, 31], ⟨156, true, (300823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [50, 58, 39, 24, 34, 22], ⟨568, true, (1776/15625)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (1776/15625)⟩, ⟨156, true, (300823/1000000)⟩, ⟨136, false, (421123/1000000)⟩, ⟨345, false, (136309/500000)⟩, ⟨145, false, (36923/125000)⟩, ⟨123, true, (181401/500000)⟩, ⟨15, true, (180197/1000000)⟩, ⟨136, true, (74523/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [51, 8, 66, 21, 30, 48], ⟨78, false, (220151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [51, 27, 25, 68, 39, 64, 11], ⟨267, true, (68597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 2, 18, 42, 71, 13, 67], ⟨236, true, (40531/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [44, 56, 42, 27, 17, 59, 58], ⟨457, true, (133601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 33, 67, 1, 36, 40, 18], ⟨56, true, (360573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 34, 68, 2, 42, 26, 72], ⟨67, true, (57903/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 35, 69, 3, 68, 14, 2], ⟨567, true, (136739/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 24, 34, 69, 70, 62, 27], ⟨467, true, (26543/250000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (26543/250000)⟩, ⟨567, true, (136739/1000000)⟩, ⟨67, true, (57903/500000)⟩, ⟨56, true, (360573/1000000)⟩, ⟨457, true, (133601/1000000)⟩, ⟨236, true, (40531/250000)⟩, ⟨267, true, (68597/500000)⟩, ⟨78, false, (220151/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [50, 9, 15, 67, 77, 40, 76], ⟨26, true, (162969/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 10, 16, 68, 45, 37], ⟨36, true, (131981/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [52, 11, 17, 69, 61, 16], ⟨56, false, (466283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [53, 12, 18, 70, 22, 16], ⟨236, true, (90151/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [54, 13, 19, 71, 73, 46], ⟨346, true, (58383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [55, 14, 20, 72, 16, 17], ⟨456, false, (23389/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [56, 15, 21, 73, 56], ⟨156, false, (485403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 32, 73, 23, 84, 47, 83], ⟨27, true, (114829/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (114829/1000000)⟩, ⟨156, false, (485403/1000000)⟩, ⟨456, false, (23389/125000)⟩, ⟨346, true, (58383/500000)⟩, ⟨236, true, (90151/500000)⟩, ⟨56, false, (466283/1000000)⟩, ⟨36, true, (131981/500000)⟩, ⟨26, true, (162969/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [58, 33, 74, 24, 19, 20], ⟨457, false, (32207/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [26, 10, 39, 76, 77, 71, 48], ⟨468, true, (13231/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [20, 71, 40, 76, 23, 28], ⟨127, true, (77581/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 72, 41, 77, 53, 39], ⟨147, true, (20199/100000)⟩⟩, ⟨.polynomial 43, [14, 42], ⟨35, true, (183687/250000)⟩⟩, ⟨.polynomial 44, [15, 73], ⟨58, true, (89457/125000)⟩⟩, ⟨.polynomial 45, [14, 75], ⟨134, true, (353011/500000)⟩⟩, ⟨.polynomial 0, [16, 76], ⟨135, true, (736589/1000000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (736589/1000000)⟩, ⟨134, true, (353011/500000)⟩, ⟨58, true, (89457/125000)⟩, ⟨35, true, (183687/250000)⟩, ⟨147, true, (20199/100000)⟩, ⟨127, true, (77581/500000)⟩, ⟨468, true, (13231/100000)⟩, ⟨457, false, (32207/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨135, true, (736589/1000000)⟩, ⟨134, true, (353011/500000)⟩, ⟨58, true, (89457/125000)⟩, ⟨35, true, (183687/250000)⟩, ⟨147, true, (20199/100000)⟩, ⟨127, true, (77581/500000)⟩, ⟨468, true, (13231/100000)⟩, ⟨457, false, (32207/125000)⟩, ⟨27, true, (114829/1000000)⟩, ⟨156, false, (485403/1000000)⟩, ⟨456, false, (23389/125000)⟩, ⟨346, true, (58383/500000)⟩, ⟨236, true, (90151/500000)⟩, ⟨56, false, (466283/1000000)⟩, ⟨36, true, (131981/500000)⟩, ⟨26, true, (162969/1000000)⟩, ⟨467, true, (26543/250000)⟩, ⟨567, true, (136739/1000000)⟩, ⟨67, true, (57903/500000)⟩, ⟨56, true, (360573/1000000)⟩, ⟨457, true, (133601/1000000)⟩, ⟨267, true, (68597/500000)⟩, ⟨78, false, (220151/500000)⟩, ⟨568, true, (1776/15625)⟩, ⟨136, false, (421123/1000000)⟩, ⟨123, true, (181401/500000)⟩, ⟨136, true, (74523/250000)⟩, ⟨68, true, (187017/1000000)⟩, ⟨157, true, (122953/500000)⟩, ⟨46, true, (72177/500000)⟩, ⟨256, true, (21053/125000)⟩, ⟨146, true, (105019/500000)⟩, ⟨367, true, (28023/250000)⟩, ⟨358, true, (3987/40000)⟩, ⟨17, true, (125909/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 29, 31, 40, 41, 42, 43, 44, 46, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [8, 58, 54], ⟨25, true, (300829/1000000)⟩⟩, ⟨.polynomial 47, [15, 30, 12], ⟨34, true, (262541/500000)⟩⟩, ⟨.polynomial 1, [46, 21, 53], ⟨36, false, (211461/500000)⟩⟩, ⟨.polynomial 48, [62, 61, 23], ⟨45, true, (319601/1000000)⟩⟩, ⟨.polynomial 49, [63, 38, 8], ⟨14, true, (420899/1000000)⟩⟩, ⟨.polynomial 50, [39, 23, 51], ⟨16, true, (66943/200000)⟩⟩, ⟨.polynomial 51, [18, 36, 57], ⟨235, true, (220863/500000)⟩⟩, ⟨.polynomial 52, [12, 28, 53], ⟨126, true, (96339/250000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (96339/250000)⟩, ⟨235, true, (220863/500000)⟩, ⟨16, true, (66943/200000)⟩, ⟨14, true, (420899/1000000)⟩, ⟨45, true, (319601/1000000)⟩, ⟨36, false, (211461/500000)⟩, ⟨34, true, (262541/500000)⟩, ⟨25, true, (300829/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [19, 40, 24], ⟨347, true, (33503/100000)⟩⟩, ⟨.polynomial 53, [25, 15, 54], ⟨478, true, (165741/500000)⟩⟩, ⟨.polynomial 71, [27, 33, 55], ⟨578, true, (343403/1000000)⟩⟩, ⟨.polynomial 7, [72, 44, 14, 68, 50], ⟨38, true, (103057/1000000)⟩⟩, ⟨.polynomial 54, [5, 38, 37, 63, 47], ⟨236, true, (47181/250000)⟩⟩, ⟨.polynomial 9, [66, 39, 14, 64, 48], ⟨346, true, (29229/250000)⟩⟩, ⟨.polynomial 55, [13, 67, 10, 7, 58], ⟨245, true, (101729/500000)⟩⟩, ⟨.polynomial 56, [75, 16, 10, 40, 53], ⟨13, true, (62283/250000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (62283/250000)⟩, ⟨245, true, (101729/500000)⟩, ⟨346, true, (29229/250000)⟩, ⟨236, true, (47181/250000)⟩, ⟨38, true, (103057/1000000)⟩, ⟨578, true, (343403/1000000)⟩, ⟨478, true, (165741/500000)⟩, ⟨347, true, (33503/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [41, 62, 8, 66, 40], ⟨127, true, (165221/1000000)⟩⟩, ⟨.polynomial 13, [18, 63, 67, 48, 41], ⟨147, true, (2023/10000)⟩⟩, ⟨.polynomial 59, [37, 44, 12, 69, 27], ⟨36, true, (285561/1000000)⟩⟩, ⟨.polynomial 59, [38, 45, 13, 70, 16], ⟨156, true, (327749/1000000)⟩⟩, ⟨.polynomial 72, [39, 69, 47, 71, 17], ⟨568, true, (60207/500000)⟩⟩, ⟨.polynomial 60, [80, 49, 79, 3, 28], ⟨17, true, (80889/500000)⟩⟩, ⟨.polynomial 73, [81, 11, 80, 12, 44], ⟨457, true, (35637/250000)⟩⟩, ⟨.polynomial 17, [11, 70, 25, 75, 65], ⟨358, true, (101117/1000000)⟩⟩]
def state20 : List Endpoint := [⟨358, true, (101117/1000000)⟩, ⟨457, true, (35637/250000)⟩, ⟨17, true, (80889/500000)⟩, ⟨568, true, (60207/500000)⟩, ⟨156, true, (327749/1000000)⟩, ⟨36, true, (285561/1000000)⟩, ⟨147, true, (2023/10000)⟩, ⟨127, true, (165221/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [50, 83, 70, 22, 74, 53, 67], ⟨367, true, (119497/1000000)⟩⟩, ⟨.polynomial 19, [25, 43, 51, 83, 76, 3, 34], ⟨37, true, (263841/1000000)⟩⟩, ⟨.polynomial 21, [82, 77, 18, 79, 81, 26, 65], ⟨146, true, (6883/31250)⟩⟩, ⟨.polynomial 22, [12, 53, 75, 52, 82, 27, 63], ⟨256, true, (37169/200000)⟩⟩, ⟨.polynomial 23, [89, 76, 31, 83, 27, 14, 67], ⟨46, true, (74471/500000)⟩⟩, ⟨.polynomial 74, [90, 6, 22, 88, 28, 20, 73], ⟨247, true, (88491/500000)⟩⟩, ⟨.polynomial 24, [33, 76, 81, 8, 49, 80, 27], ⟨157, true, (138217/500000)⟩⟩, ⟨.polynomial 63, [27, 76, 89, 37, 90, 10, 38], ⟨68, true, (103289/500000)⟩⟩]
def state21 : List Endpoint := [⟨68, true, (103289/500000)⟩, ⟨157, true, (138217/500000)⟩, ⟨247, true, (88491/500000)⟩, ⟨46, true, (74471/500000)⟩, ⟨256, true, (37169/200000)⟩, ⟨146, true, (6883/31250)⟩, ⟨37, true, (263841/1000000)⟩, ⟨367, true, (119497/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨68, true, (103289/500000)⟩, ⟨157, true, (138217/500000)⟩, ⟨247, true, (88491/500000)⟩, ⟨46, true, (74471/500000)⟩, ⟨256, true, (37169/200000)⟩, ⟨146, true, (6883/31250)⟩, ⟨37, true, (263841/1000000)⟩, ⟨367, true, (119497/1000000)⟩, ⟨358, true, (101117/1000000)⟩, ⟨457, true, (35637/250000)⟩, ⟨17, true, (80889/500000)⟩, ⟨568, true, (60207/500000)⟩, ⟨156, true, (327749/1000000)⟩, ⟨36, true, (285561/1000000)⟩, ⟨147, true, (2023/10000)⟩, ⟨127, true, (165221/1000000)⟩, ⟨13, true, (62283/250000)⟩, ⟨346, true, (29229/250000)⟩, ⟨236, true, (47181/250000)⟩, ⟨38, true, (103057/1000000)⟩, ⟨478, true, (165741/500000)⟩, ⟨25, true, (300829/1000000)⟩, ⟨135, true, (736589/1000000)⟩, ⟨134, true, (353011/500000)⟩, ⟨27, true, (114829/1000000)⟩, ⟨456, false, (23389/125000)⟩, ⟨56, false, (466283/1000000)⟩, ⟨26, true, (162969/1000000)⟩, ⟨567, true, (136739/1000000)⟩, ⟨56, true, (360573/1000000)⟩, ⟨267, true, (68597/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 31, 32, 33, 40, 42, 45, 47, 49, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [13, 29, 47], ⟨35, true, (369567/500000)⟩⟩, ⟨.polynomial 64, [4, 27, 26], ⟨45, false, (504453/1000000)⟩⟩, ⟨.polynomial 29, [56, 55, 11], ⟨45, true, (82137/250000)⟩⟩, ⟨.polynomial 65, [57, 13, 17], ⟨14, true, (228539/500000)⟩⟩, ⟨.polynomial 66, [22, 55, 21], ⟨234, true, (4983/12500)⟩⟩, ⟨.polynomial 32, [23, 9, 52], ⟨235, true, (467569/1000000)⟩⟩, ⟨.polynomial 67, [21, 36, 48], ⟨126, true, (79083/200000)⟩⟩, ⟨.polynomial 68, [38, 53, 8], ⟨357, false, (507061/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, false, (507061/1000000)⟩, ⟨126, true, (79083/200000)⟩, ⟨235, true, (467569/1000000)⟩, ⟨234, true, (4983/12500)⟩, ⟨14, true, (228539/500000)⟩, ⟨45, true, (82137/250000)⟩, ⟨45, false, (504453/1000000)⟩, ⟨35, true, (369567/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [55, 15, 36], ⟨357, true, (87309/250000)⟩⟩, ⟨.polynomial 37, [55, 16, 51], ⟨136, true, (305497/1000000)⟩⟩, ⟨.polynomial 69, [6, 8], ⟨15, true, (231687/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨123, true, (4983/12500)⟩⟩, ⟨.polynomial 41, [35], ⟨145, false, (146989/500000)⟩⟩, ⟨.polynomial 42, [35], ⟨345, false, (263411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [54, 61, 43, 27, 30, 45], ⟨136, false, (396487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [55, 6, 68, 21, 55], ⟨37, false, (434259/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, false, (434259/1000000)⟩, ⟨136, false, (396487/1000000)⟩, ⟨345, false, (263411/1000000)⟩, ⟨145, false, (146989/500000)⟩, ⟨123, true, (4983/12500)⟩, ⟨15, true, (231687/1000000)⟩, ⟨136, true, (305497/1000000)⟩, ⟨357, true, (87309/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 7, 69, 22, 35, 53], ⟨78, false, (105831/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [57, 8, 70, 23, 14, 66], ⟨457, true, (144013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [57, 32, 28, 72, 45, 69, 11], ⟨267, true, (37287/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 36, 70, 37, 40, 18, 16], ⟨56, true, (370517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 37, 71, 38, 44, 26, 74], ⟨67, true, (6047/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 38, 72, 39, 71, 12, 3], ⟨567, true, (143693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 23, 37, 72, 73, 66, 27], ⟨467, true, (53661/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 35, 13, 70, 79, 44, 78], ⟨26, true, (165437/1000000)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (165437/1000000)⟩, ⟨467, true, (53661/500000)⟩, ⟨567, true, (143693/1000000)⟩, ⟨67, true, (6047/50000)⟩, ⟨56, true, (370517/1000000)⟩, ⟨267, true, (37287/250000)⟩, ⟨457, true, (144013/1000000)⟩, ⟨78, false, (105831/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [55, 36, 14, 71, 64, 13], ⟨56, false, (226707/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [56, 37, 15, 72, 19, 13], ⟨236, true, (102633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [57, 38, 16, 73, 75, 49], ⟨346, true, (117959/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [58, 39, 17, 74, 58], ⟨156, false, (238999/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 29, 74, 19, 84, 49, 83], ⟨27, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [60, 30, 75, 20, 15, 16], ⟨457, false, (126573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [22, 8, 37, 77, 78, 73, 50], ⟨468, true, (136739/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [16, 73, 38, 77, 19, 24], ⟨127, true, (186253/1000000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (186253/1000000)⟩, ⟨468, true, (136739/1000000)⟩, ⟨457, false, (126573/500000)⟩, ⟨27, true, (115051/1000000)⟩, ⟨156, false, (238999/500000)⟩, ⟨346, true, (117959/1000000)⟩, ⟨236, true, (102633/500000)⟩, ⟨56, false, (226707/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 74, 39, 78, 55, 37], ⟨147, true, (217267/1000000)⟩⟩, ⟨.polynomial 44, [12, 74], ⟨58, true, (72079/100000)⟩⟩, ⟨.polynomial 45, [11, 76], ⟨134, true, (176793/250000)⟩⟩, ⟨.polynomial 0, [13, 77], ⟨135, true, (743543/1000000)⟩⟩, ⟨.polynomial 46, [7, 89, 86], ⟨25, true, (301051/1000000)⟩⟩, ⟨.polynomial 47, [50, 40, 10], ⟨34, true, (276231/500000)⟩⟩, ⟨.polynomial 1, [51, 18, 85], ⟨35, true, (374539/500000)⟩⟩, ⟨.polynomial 1, [79, 19, 86], ⟨36, false, (206489/500000)⟩⟩]
def state26 : List Endpoint := [⟨36, false, (206489/500000)⟩, ⟨35, true, (374539/500000)⟩, ⟨34, true, (276231/500000)⟩, ⟨25, true, (301051/1000000)⟩, ⟨135, true, (743543/1000000)⟩, ⟨134, true, (176793/250000)⟩, ⟨58, true, (72079/100000)⟩, ⟨147, true, (217267/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨36, false, (206489/500000)⟩, ⟨35, true, (374539/500000)⟩, ⟨34, true, (276231/500000)⟩, ⟨25, true, (301051/1000000)⟩, ⟨135, true, (743543/1000000)⟩, ⟨134, true, (176793/250000)⟩, ⟨58, true, (72079/100000)⟩, ⟨147, true, (217267/1000000)⟩, ⟨127, true, (186253/1000000)⟩, ⟨468, true, (136739/1000000)⟩, ⟨457, false, (126573/500000)⟩, ⟨27, true, (115051/1000000)⟩, ⟨156, false, (238999/500000)⟩, ⟨346, true, (117959/1000000)⟩, ⟨236, true, (102633/500000)⟩, ⟨56, false, (226707/500000)⟩, ⟨26, true, (165437/1000000)⟩, ⟨467, true, (53661/500000)⟩, ⟨567, true, (143693/1000000)⟩, ⟨67, true, (6047/50000)⟩, ⟨56, true, (370517/1000000)⟩, ⟨267, true, (37287/250000)⟩, ⟨457, true, (144013/1000000)⟩, ⟨78, false, (105831/250000)⟩, ⟨37, false, (434259/1000000)⟩, ⟨136, false, (396487/1000000)⟩, ⟨345, false, (263411/1000000)⟩, ⟨123, true, (4983/12500)⟩, ⟨136, true, (305497/1000000)⟩, ⟨68, true, (103289/500000)⟩, ⟨157, true, (138217/500000)⟩, ⟨247, true, (88491/500000)⟩, ⟨46, true, (74471/500000)⟩, ⟨256, true, (37169/200000)⟩, ⟨146, true, (6883/31250)⟩, ⟨367, true, (119497/1000000)⟩, ⟨358, true, (101117/1000000)⟩, ⟨17, true, (80889/500000)⟩, ⟨568, true, (60207/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [62, 61, 22], ⟨45, true, (330013/1000000)⟩⟩, ⟨.polynomial 49, [63, 38, 8], ⟨14, true, (94409/200000)⟩⟩, ⟨.polynomial 75, [34, 31, 11], ⟨48, true, (492259/1000000)⟩⟩, ⟨.polynomial 76, [18, 22, 21], ⟨57, false, (188781/1000000)⟩⟩, ⟨.polynomial 50, [41, 23, 54], ⟨16, true, (187859/500000)⟩⟩, ⟨.polynomial 77, [19, 64, 18], ⟨234, true, (16649/40000)⟩⟩, ⟨.polynomial 51, [20, 39, 61], ⟨235, true, (484111/1000000)⟩⟩, ⟨.polynomial 78, [38, 15, 14], ⟨124, true, (290251/500000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (290251/500000)⟩, ⟨235, true, (484111/1000000)⟩, ⟨234, true, (16649/40000)⟩, ⟨16, true, (187859/500000)⟩, ⟨57, false, (188781/1000000)⟩, ⟨48, true, (492259/1000000)⟩, ⟨14, true, (94409/200000)⟩, ⟨45, true, (330013/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [16, 29, 58], ⟨126, true, (428401/1000000)⟩⟩, ⟨.polynomial 70, [22, 44, 26], ⟨347, true, (172389/500000)⟩⟩, ⟨.polynomial 53, [27, 19, 59], ⟨478, true, (337061/1000000)⟩⟩, ⟨.polynomial 71, [29, 49, 60], ⟨578, true, (357107/1000000)⟩⟩, ⟨.polynomial 7, [76, 48, 13, 72, 55], ⟨38, true, (21001/200000)⟩⟩, ⟨.polynomial 54, [6, 41, 40, 68, 52], ⟨236, true, (211031/1000000)⟩⟩, ⟨.polynomial 56, [77, 19, 12, 41, 56], ⟨13, true, (11589/40000)⟩⟩, ⟨.polynomial 57, [42, 65, 6, 69, 40], ⟨127, true, (19399/100000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (19399/100000)⟩, ⟨13, true, (11589/40000)⟩, ⟨236, true, (211031/1000000)⟩, ⟨38, true, (21001/200000)⟩, ⟨578, true, (357107/1000000)⟩, ⟨478, true, (337061/1000000)⟩, ⟨347, true, (172389/500000)⟩, ⟨126, true, (428401/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [21, 66, 70, 50, 41], ⟨147, true, (217537/1000000)⟩⟩, ⟨.polynomial 59, [37, 45, 12, 72, 29], ⟨36, true, (19369/62500)⟩⟩, ⟨.polynomial 59, [38, 46, 13, 73, 18], ⟨156, true, (44837/125000)⟩⟩, ⟨.polynomial 72, [39, 72, 48, 74, 19], ⟨568, true, (64979/500000)⟩⟩, ⟨.polynomial 60, [82, 50, 81, 3, 30], ⟨17, true, (181473/1000000)⟩⟩, ⟨.polynomial 73, [83, 9, 82, 10, 44], ⟨457, true, (152501/1000000)⟩⟩, ⟨.polynomial 17, [9, 73, 28, 78, 68], ⟨358, true, (12749/125000)⟩⟩, ⟨.polynomial 61, [51, 85, 73, 25, 77, 55, 70], ⟨367, true, (3109/25000)⟩⟩]
def state29 : List Endpoint := [⟨367, true, (3109/25000)⟩, ⟨358, true, (12749/125000)⟩, ⟨457, true, (152501/1000000)⟩, ⟨17, true, (181473/1000000)⟩, ⟨568, true, (64979/500000)⟩, ⟨156, true, (44837/125000)⟩, ⟨36, true, (19369/62500)⟩, ⟨147, true, (217537/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 79, [18, 85, 81, 35, 17, 86, 48], ⟨245, true, (45107/200000)⟩⟩, ⟨.polynomial 19, [29, 44, 53, 86, 80, 4, 37], ⟨37, true, (35359/125000)⟩⟩, ⟨.polynomial 21, [18, 81, 17, 83, 85, 30, 69], ⟨146, true, (58449/250000)⟩⟩, ⟨.polynomial 22, [2, 55, 79, 54, 86, 31, 67], ⟨256, true, (199799/1000000)⟩⟩, ⟨.polynomial 80, [27, 81, 79, 10, 25, 83, 73], ⟨346, true, (120129/1000000)⟩⟩, ⟨.polynomial 23, [93, 81, 30, 88, 32, 0, 72], ⟨46, true, (152031/1000000)⟩⟩, ⟨.polynomial 74, [94, 8, 23, 92, 33, 20, 78], ⟨247, true, (11623/62500)⟩⟩, ⟨.polynomial 24, [32, 81, 86, 10, 51, 85, 31], ⟨157, true, (4578/15625)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (4578/15625)⟩, ⟨247, true, (11623/62500)⟩, ⟨46, true, (152031/1000000)⟩, ⟨346, true, (120129/1000000)⟩, ⟨256, true, (199799/1000000)⟩, ⟨146, true, (58449/250000)⟩, ⟨37, true, (35359/125000)⟩, ⟨245, true, (45107/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨157, true, (4578/15625)⟩, ⟨247, true, (11623/62500)⟩, ⟨46, true, (152031/1000000)⟩, ⟨346, true, (120129/1000000)⟩, ⟨256, true, (199799/1000000)⟩, ⟨146, true, (58449/250000)⟩, ⟨37, true, (35359/125000)⟩, ⟨367, true, (3109/25000)⟩, ⟨358, true, (12749/125000)⟩, ⟨457, true, (152501/1000000)⟩, ⟨17, true, (181473/1000000)⟩, ⟨568, true, (64979/500000)⟩, ⟨156, true, (44837/125000)⟩, ⟨36, true, (19369/62500)⟩, ⟨147, true, (217537/1000000)⟩, ⟨127, true, (19399/100000)⟩, ⟨13, true, (11589/40000)⟩, ⟨236, true, (211031/1000000)⟩, ⟨38, true, (21001/200000)⟩, ⟨478, true, (337061/1000000)⟩, ⟨57, false, (188781/1000000)⟩, ⟨45, true, (330013/1000000)⟩, ⟨25, true, (301051/1000000)⟩, ⟨134, true, (176793/250000)⟩, ⟨468, true, (136739/1000000)⟩, ⟨457, false, (126573/500000)⟩, ⟨27, true, (115051/1000000)⟩, ⟨26, true, (165437/1000000)⟩, ⟨567, true, (143693/1000000)⟩, ⟨56, true, (370517/1000000)⟩, ⟨267, true, (37287/250000)⟩, ⟨345, false, (263411/1000000)⟩, ⟨136, true, (305497/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 28, 31, 35, 37, 41, 42, 43, 48, 50, 52, 53, 58, 60, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [21, 40, 52, 24, 53, 11, 25], ⟨68, true, (219217/1000000)⟩⟩, ⟨.polynomial 81, [40, 22, 32], ⟨34, false, (809893/1000000)⟩⟩, ⟨.polynomial 82, [15, 4, 5], ⟨34, true, (36379/62500)⟩⟩, ⟨.polynomial 27, [16, 32, 49], ⟨35, true, (773421/1000000)⟩⟩, ⟨.polynomial 29, [57, 56, 13], ⟨45, true, (338501/1000000)⟩⟩, ⟨.polynomial 83, [25, 15, 5], ⟨15, true, (71421/250000)⟩⟩, ⟨.polynomial 66, [23, 56, 9], ⟨234, true, (2651/6250)⟩⟩, ⟨.polynomial 32, [24, 11, 53], ⟨235, true, (50383/100000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (50383/100000)⟩, ⟨234, true, (2651/6250)⟩, ⟨15, true, (71421/250000)⟩, ⟨45, true, (338501/1000000)⟩, ⟨35, true, (773421/1000000)⟩, ⟨34, true, (36379/62500)⟩, ⟨34, false, (809893/1000000)⟩, ⟨68, true, (219217/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [23, 38, 49], ⟨126, true, (218069/500000)⟩⟩, ⟨.polynomial 35, [55, 41, 21], ⟨135, true, (757193/1000000)⟩⟩, ⟨.polynomial 68, [43, 55, 10], ⟨357, false, (490503/1000000)⟩⟩, ⟨.polynomial 36, [57, 18, 39], ⟨357, true, (361053/1000000)⟩⟩, ⟨.polynomial 37, [57, 19, 53], ⟨136, true, (7759/25000)⟩⟩, ⟨.polynomial 40, [6], ⟨123, true, (2651/6250)⟩⟩, ⟨.polynomial 42, [4], ⟨345, false, (242807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [54, 61, 44, 28, 31, 48], ⟨136, false, (95559/250000)⟩⟩]
def state32 : List Endpoint := [⟨136, false, (95559/250000)⟩, ⟨345, false, (242807/1000000)⟩, ⟨123, true, (2651/6250)⟩, ⟨136, true, (7759/25000)⟩, ⟨357, true, (361053/1000000)⟩, ⟨357, false, (490503/1000000)⟩, ⟨135, true, (757193/1000000)⟩, ⟨126, true, (218069/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 4, 68, 22, 34, 53], ⟨78, false, (4113/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [56, 5, 69, 23, 12, 65], ⟨457, true, (76271/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 32, 28, 71, 45, 68, 9], ⟨267, true, (156307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 22, 69, 36, 41, 15, 14], ⟨56, true, (379587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 23, 70, 37, 46, 26, 73], ⟨67, true, (15471/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 24, 71, 38, 70, 9, 3], ⟨567, true, (14981/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 22, 37, 71, 72, 65, 27], ⟨467, true, (21769/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [56, 35, 10, 69, 78, 45, 77], ⟨26, true, (166669/1000000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (166669/1000000)⟩, ⟨467, true, (21769/200000)⟩, ⟨567, true, (14981/100000)⟩, ⟨67, true, (15471/125000)⟩, ⟨56, true, (379587/1000000)⟩, ⟨267, true, (156307/1000000)⟩, ⟨457, true, (76271/500000)⟩, ⟨78, false, (4113/10000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [57, 36, 11, 70, 63, 18], ⟨56, false, (221411/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [58, 37, 12, 71, 17, 11], ⟨236, true, (223407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [59, 38, 13, 72, 59], ⟨156, false, (94627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 27, 72, 15, 82, 49, 81], ⟨27, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [17, 6, 35, 74, 75, 70, 47], ⟨468, true, (69637/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [13, 70, 36, 74, 15, 20], ⟨127, true, (104657/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 71, 37, 75, 53, 35], ⟨147, true, (114471/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,6, false⟩, [15, 72, 38, 76, 77, 4], ⟨567, false, (55069/250000)⟩⟩]
def state34 : List Endpoint := [⟨567, false, (55069/250000)⟩, ⟨147, true, (114471/500000)⟩, ⟨127, true, (104657/500000)⟩, ⟨468, true, (69637/500000)⟩, ⟨27, true, (4603/40000)⟩, ⟨156, false, (94627/200000)⟩, ⟨236, true, (223407/1000000)⟩, ⟨56, false, (221411/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨567, false, (55069/250000)⟩, ⟨147, true, (114471/500000)⟩, ⟨127, true, (104657/500000)⟩, ⟨468, true, (69637/500000)⟩, ⟨27, true, (4603/40000)⟩, ⟨156, false, (94627/200000)⟩, ⟨236, true, (223407/1000000)⟩, ⟨56, false, (221411/500000)⟩, ⟨26, true, (166669/1000000)⟩, ⟨467, true, (21769/200000)⟩, ⟨567, true, (14981/100000)⟩, ⟨67, true, (15471/125000)⟩, ⟨56, true, (379587/1000000)⟩, ⟨267, true, (156307/1000000)⟩, ⟨457, true, (76271/500000)⟩, ⟨78, false, (4113/10000)⟩, ⟨136, false, (95559/250000)⟩, ⟨345, false, (242807/1000000)⟩, ⟨123, true, (2651/6250)⟩, ⟨136, true, (7759/25000)⟩, ⟨34, true, (36379/62500)⟩, ⟨34, false, (809893/1000000)⟩, ⟨68, true, (219217/1000000)⟩, ⟨157, true, (4578/15625)⟩, ⟨247, true, (11623/62500)⟩, ⟨46, true, (152031/1000000)⟩, ⟨256, true, (199799/1000000)⟩, ⟨358, true, (12749/125000)⟩, ⟨17, true, (181473/1000000)⟩, ⟨568, true, (64979/500000)⟩, ⟨156, true, (44837/125000)⟩, ⟨36, true, (19369/62500)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 31, 32, 33, 34, 36, 40, 42, 43, 44, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [9, 40], ⟨134, true, (141739/200000)⟩⟩, ⟨.polynomial 46, [5, 52, 49], ⟨25, true, (12043/40000)⟩⟩, ⟨.polynomial 1, [33, 14, 47], ⟨35, true, (782491/1000000)⟩⟩, ⟨.polynomial 1, [41, 15, 48], ⟨36, false, (100977/250000)⟩⟩, ⟨.polynomial 48, [56, 55, 18], ⟨45, true, (169271/500000)⟩⟩, ⟨.polynomial 75, [30, 27, 8], ⟨48, true, (255261/500000)⟩⟩, ⟨.polynomial 76, [13, 17, 16], ⟨57, false, (42311/250000)⟩⟩, ⟨.polynomial 50, [35, 18, 47], ⟨16, true, (398241/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (398241/1000000)⟩, ⟨57, false, (42311/250000)⟩, ⟨48, true, (255261/500000)⟩, ⟨45, true, (169271/500000)⟩, ⟨36, false, (100977/250000)⟩, ⟨35, true, (782491/1000000)⟩, ⟨25, true, (12043/40000)⟩, ⟨134, true, (141739/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [14, 34, 53], ⟨235, true, (258103/500000)⟩⟩, ⟨.polynomial 78, [33, 11, 10], ⟨124, true, (19507/31250)⟩⟩, ⟨.polynomial 52, [12, 23, 50], ⟨126, true, (458621/1000000)⟩⟩, ⟨.polynomial 4, [56, 30, 41], ⟨135, true, (95257/125000)⟩⟩, ⟨.polynomial 53, [21, 15, 51], ⟨478, true, (341119/1000000)⟩⟩, ⟨.polynomial 71, [23, 42, 52], ⟨578, true, (11649/31250)⟩⟩, ⟨.polynomial 84, [12, 25, 22, 65, 21], ⟨27, true, (119153/1000000)⟩⟩, ⟨.polynomial 7, [69, 42, 12, 65, 49], ⟨38, true, (2731/25000)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (2731/25000)⟩, ⟨27, true, (119153/1000000)⟩, ⟨578, true, (11649/31250)⟩, ⟨478, true, (341119/1000000)⟩, ⟨135, true, (95257/125000)⟩, ⟨126, true, (458621/1000000)⟩, ⟨124, true, (19507/31250)⟩, ⟨235, true, (258103/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 85, [13, 62, 0, 63, 37], ⟨358, true, (6657/62500)⟩⟩, ⟨.polynomial 54, [8, 36, 35, 62, 49], ⟨236, true, (22779/100000)⟩⟩, ⟨.polynomial 86, [15, 59, 13, 1, 54], ⟨345, true, (24833/200000)⟩⟩, ⟨.polynomial 57, [37, 59, 8, 63, 35], ⟨127, true, (42957/200000)⟩⟩, ⟨.polynomial 59, [32, 39, 12, 65, 25], ⟨36, true, (163637/500000)⟩⟩, ⟨.polynomial 59, [33, 40, 13, 66, 17], ⟨156, true, (383367/1000000)⟩⟩, ⟨.polynomial 72, [34, 65, 44, 67, 18], ⟨568, true, (68937/500000)⟩⟩, ⟨.polynomial 14, [35, 62, 34, 0, 23], ⟨68, true, (7429/31250)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (7429/31250)⟩, ⟨568, true, (68937/500000)⟩, ⟨156, true, (383367/1000000)⟩, ⟨36, true, (163637/500000)⟩, ⟨127, true, (42957/200000)⟩, ⟨345, true, (24833/200000)⟩, ⟨236, true, (22779/100000)⟩, ⟨358, true, (6657/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 73, [76, 10, 75, 11, 39], ⟨457, true, (80709/500000)⟩⟩, ⟨.polynomial 87, [76, 65, 36, 48, 25], ⟨17, true, (203889/1000000)⟩⟩, ⟨.polynomial 61, [45, 78, 66, 46, 70, 51, 63], ⟨367, true, (64499/500000)⟩⟩, ⟨.polynomial 19, [15, 38, 46, 78, 72, 1, 32], ⟨37, true, (75107/250000)⟩⟩, ⟨.polynomial 21, [18, 73, 17, 9, 77, 16, 62], ⟨146, true, (246841/1000000)⟩⟩, ⟨.polynomial 80, [24, 72, 70, 8, 23, 74, 65], ⟨346, true, (62407/500000)⟩⟩, ⟨.polynomial 23, [84, 72, 27, 79, 28, 0, 64], ⟨46, true, (31607/200000)⟩⟩, ⟨.polynomial 88, [51, 71, 1, 5, 0, 75, 27], ⟨147, true, (233413/1000000)⟩⟩]
def state38 : List Endpoint := [⟨147, true, (233413/1000000)⟩, ⟨46, true, (31607/200000)⟩, ⟨346, true, (62407/500000)⟩, ⟨146, true, (246841/1000000)⟩, ⟨37, true, (75107/250000)⟩, ⟨367, true, (64499/500000)⟩, ⟨17, true, (203889/1000000)⟩, ⟨457, true, (80709/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨147, true, (233413/1000000)⟩, ⟨46, true, (31607/200000)⟩, ⟨346, true, (62407/500000)⟩, ⟨146, true, (246841/1000000)⟩, ⟨37, true, (75107/250000)⟩, ⟨367, true, (64499/500000)⟩, ⟨17, true, (203889/1000000)⟩, ⟨457, true, (80709/500000)⟩, ⟨68, true, (7429/31250)⟩, ⟨568, true, (68937/500000)⟩, ⟨156, true, (383367/1000000)⟩, ⟨36, true, (163637/500000)⟩, ⟨127, true, (42957/200000)⟩, ⟨345, true, (24833/200000)⟩, ⟨236, true, (22779/100000)⟩, ⟨358, true, (6657/62500)⟩, ⟨38, true, (2731/25000)⟩, ⟨27, true, (119153/1000000)⟩, ⟨478, true, (341119/1000000)⟩, ⟨57, false, (42311/250000)⟩, ⟨45, true, (169271/500000)⟩, ⟨36, false, (100977/250000)⟩, ⟨35, true, (782491/1000000)⟩, ⟨134, true, (141739/200000)⟩, ⟨56, false, (221411/500000)⟩, ⟨26, true, (166669/1000000)⟩, ⟨567, true, (14981/100000)⟩, ⟨67, true, (15471/125000)⟩, ⟨56, true, (379587/1000000)⟩, ⟨267, true, (156307/1000000)⟩, ⟨345, false, (242807/1000000)⟩, ⟨136, true, (7759/25000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25, 27, 28, 29, 31, 39, 40, 42, 43, 44, 45, 49, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [22, 39, 43, 6, 28, 42, 21], ⟨157, true, (157257/500000)⟩⟩, ⟨.polynomial 89, [18, 49, 46], ⟨25, true, (305153/1000000)⟩⟩, ⟨.polynomial 81, [39, 22, 32], ⟨34, false, (19519/25000)⟩⟩, ⟨.polynomial 82, [14, 4, 5], ⟨34, true, (610123/1000000)⟩⟩, ⟨.polynomial 27, [15, 32, 47], ⟨35, true, (799861/1000000)⟩⟩, ⟨.polynomial 29, [54, 53, 12], ⟨45, true, (173709/500000)⟩⟩, ⟨.polynomial 65, [55, 12, 6], ⟨14, true, (265151/500000)⟩⟩, ⟨.polynomial 83, [26, 13, 6], ⟨15, true, (349159/1000000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (349159/1000000)⟩, ⟨14, true, (265151/500000)⟩, ⟨45, true, (173709/500000)⟩, ⟨35, true, (799861/1000000)⟩, ⟨34, true, (610123/1000000)⟩, ⟨34, false, (19519/25000)⟩, ⟨25, true, (305153/1000000)⟩, ⟨157, true, (157257/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 66, [22, 54, 10], ⟨234, true, (111401/250000)⟩⟩, ⟨.polynomial 67, [21, 38, 48], ⟨126, true, (116023/250000)⟩⟩, ⟨.polynomial 35, [53, 41, 20], ⟨135, true, (786727/1000000)⟩⟩, ⟨.polynomial 36, [54, 16, 37], ⟨357, true, (11619/31250)⟩⟩, ⟨.polynomial 37, [54, 17, 51], ⟨136, true, (157499/500000)⟩⟩, ⟨.polynomial 40, [4], ⟨123, true, (111401/250000)⟩⟩, ⟨.polynomial 90, [6], ⟨13, true, (349159/1000000)⟩⟩, ⟨.polynomial 41, [38], ⟨145, false, (58261/200000)⟩⟩]
def state40 : List Endpoint := [⟨145, false, (58261/200000)⟩, ⟨13, true, (349159/1000000)⟩, ⟨123, true, (111401/250000)⟩, ⟨136, true, (157499/500000)⟩, ⟨357, true, (11619/31250)⟩, ⟨135, true, (786727/1000000)⟩, ⟨126, true, (116023/250000)⟩, ⟨234, true, (111401/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [29], ⟨135, false, (175167/200000)⟩⟩, ⟨.polynomial 42, [6], ⟨345, false, (213273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 61, 46, 29, 3, 1], ⟨136, false, (91639/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 7, 67, 23, 35, 54], ⟨78, false, (12503/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 20, 26, 69, 45, 66, 10], ⟨267, true, (40417/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,2, false⟩, [45, 47, 48, 69, 19, 46], ⟨27, true, (120293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, false⟩, [57, 31, 30, 50, 16, 62], ⟨456, true, (3797/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 25, 69, 37, 21, 18, 17], ⟨56, true, (7789/20000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (7789/20000)⟩, ⟨456, true, (3797/40000)⟩, ⟨27, true, (120293/1000000)⟩, ⟨267, true, (40417/250000)⟩, ⟨78, false, (12503/31250)⟩, ⟨136, false, (91639/250000)⟩, ⟨345, false, (213273/1000000)⟩, ⟨135, false, (175167/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 26, 70, 38, 2, 28, 73], ⟨67, true, (12739/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 27, 71, 39, 70, 13, 32], ⟨567, true, (155901/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 25, 38, 71, 72, 3, 29], ⟨467, true, (55407/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 37, 14, 70, 78, 25, 77], ⟨26, true, (169301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [11, 38, 15, 71, 25, 22, 21], ⟨46, false, (14737/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [12, 39, 16, 72, 66, 21], ⟨56, false, (215557/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 40, 17, 73, 12, 14], ⟨456, false, (7619/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 41, 18, 74, 14], ⟨156, false, (467837/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, false, (467837/1000000)⟩, ⟨456, false, (7619/50000)⟩, ⟨56, false, (215557/500000)⟩, ⟨46, false, (14737/62500)⟩, ⟨26, true, (169301/1000000)⟩, ⟨467, true, (55407/500000)⟩, ⟨567, true, (155901/1000000)⟩, ⟨67, true, (12739/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨156, false, (467837/1000000)⟩, ⟨456, false, (7619/50000)⟩, ⟨56, false, (215557/500000)⟩, ⟨46, false, (14737/62500)⟩, ⟨26, true, (169301/1000000)⟩, ⟨467, true, (55407/500000)⟩, ⟨567, true, (155901/1000000)⟩, ⟨67, true, (12739/100000)⟩, ⟨56, true, (7789/20000)⟩, ⟨27, true, (120293/1000000)⟩, ⟨267, true, (40417/250000)⟩, ⟨78, false, (12503/31250)⟩, ⟨136, false, (91639/250000)⟩, ⟨135, false, (175167/200000)⟩, ⟨123, true, (111401/250000)⟩, ⟨136, true, (157499/500000)⟩, ⟨357, true, (11619/31250)⟩, ⟨126, true, (116023/250000)⟩, ⟨45, true, (173709/500000)⟩, ⟨34, true, (610123/1000000)⟩, ⟨34, false, (19519/25000)⟩, ⟨157, true, (157257/500000)⟩, ⟨46, true, (31607/200000)⟩, ⟨367, true, (64499/500000)⟩, ⟨17, true, (203889/1000000)⟩, ⟨68, true, (7429/31250)⟩, ⟨568, true, (68937/500000)⟩, ⟨156, true, (383367/1000000)⟩, ⟨36, true, (163637/500000)⟩, ⟨345, true, (24833/200000)⟩, ⟨358, true, (6657/62500)⟩, ⟨478, true, (341119/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 26, 28, 29, 31, 33, 37, 38, 40, 41, 42, 43, 45, 47, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [13, 21, 41, 16, 13], ⟨357, false, (468321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [0, 7, 24, 43, 44, 40, 32], ⟨468, true, (142271/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 40, 25, 43, 16, 19], ⟨127, true, (230801/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,6, false⟩, [15, 41, 26, 44, 45, 3], ⟨567, false, (4137/20000)⟩⟩, ⟨.polynomial 46, [13, 51, 48], ⟨25, true, (306293/1000000)⟩⟩, ⟨.polynomial 1, [33, 13, 47], ⟨35, true, (202431/250000)⟩⟩, ⟨.polynomial 1, [42, 14, 48], ⟨36, false, (78809/200000)⟩⟩, ⟨.polynomial 75, [29, 32, 5], ⟨48, true, (269017/500000)⟩⟩]
def state43 : List Endpoint := [⟨48, true, (269017/500000)⟩, ⟨36, false, (78809/200000)⟩, ⟨35, true, (202431/250000)⟩, ⟨25, true, (306293/1000000)⟩, ⟨567, false, (4137/20000)⟩, ⟨127, true, (230801/1000000)⟩, ⟨468, true, (142271/1000000)⟩, ⟨357, false, (468321/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 76, [10, 15, 14], ⟨57, false, (147823/1000000)⟩⟩, ⟨.polynomial 50, [33, 16, 47], ⟨16, true, (424279/1000000)⟩⟩, ⟨.polynomial 52, [7, 20, 48], ⟨126, true, (485469/1000000)⟩⟩, ⟨.polynomial 4, [53, 26, 38], ⟨135, true, (158273/200000)⟩⟩, ⟨.polynomial 53, [17, 10, 49], ⟨478, true, (69217/200000)⟩⟩, ⟨.polynomial 71, [19, 39, 50], ⟨578, true, (15471/40000)⟩⟩, ⟨.polynomial 7, [63, 44, 8, 60, 46], ⟨38, true, (56581/500000)⟩⟩, ⟨.polynomial 85, [9, 58, 0, 44, 35], ⟨358, true, (57223/500000)⟩⟩]
def state44 : List Endpoint := [⟨358, true, (57223/500000)⟩, ⟨38, true, (56581/500000)⟩, ⟨578, true, (15471/40000)⟩, ⟨478, true, (69217/200000)⟩, ⟨135, true, (158273/200000)⟩, ⟨126, true, (485469/1000000)⟩, ⟨16, true, (424279/1000000)⟩, ⟨57, false, (147823/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 86, [10, 55, 34, 0, 50], ⟨345, true, (65639/500000)⟩⟩, ⟨.polynomial 91, [35, 43, 25, 56, 51], ⟨456, true, (95971/1000000)⟩⟩, ⟨.polynomial 92, [22, 0, 26, 63, 21], ⟨256, true, (222513/1000000)⟩⟩, ⟨.polynomial 59, [27, 34, 9, 61, 19], ⟨36, true, (1083/3125)⟩⟩, ⟨.polynomial 59, [28, 35, 10, 62, 13], ⟨156, true, (20573/50000)⟩⟩, ⟨.polynomial 72, [29, 61, 46, 63, 14], ⟨568, true, (74011/500000)⟩⟩, ⟨.polynomial 93, [3, 37, 11, 64, 22], ⟨236, true, (61581/250000)⟩⟩, ⟨.polynomial 94, [70, 33, 30, 67, 19], ⟨27, true, (3249/25000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (3249/25000)⟩, ⟨236, true, (61581/250000)⟩, ⟨568, true, (74011/500000)⟩, ⟨156, true, (20573/50000)⟩, ⟨36, true, (1083/3125)⟩, ⟨256, true, (222513/1000000)⟩, ⟨456, true, (95971/1000000)⟩, ⟨345, true, (65639/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨27, true, (3249/25000)⟩, ⟨236, true, (61581/250000)⟩, ⟨568, true, (74011/500000)⟩, ⟨156, true, (20573/50000)⟩, ⟨36, true, (1083/3125)⟩, ⟨345, true, (65639/500000)⟩, ⟨578, true, (15471/40000)⟩, ⟨478, true, (69217/200000)⟩, ⟨135, true, (158273/200000)⟩, ⟨57, false, (147823/1000000)⟩, ⟨48, true, (269017/500000)⟩, ⟨36, false, (78809/200000)⟩, ⟨35, true, (202431/250000)⟩, ⟨25, true, (306293/1000000)⟩, ⟨567, false, (4137/20000)⟩, ⟨468, true, (142271/1000000)⟩, ⟨156, false, (467837/1000000)⟩, ⟨456, false, (7619/50000)⟩, ⟨56, false, (215557/500000)⟩, ⟨67, true, (12739/100000)⟩, ⟨56, true, (7789/20000)⟩, ⟨78, false, (12503/31250)⟩, ⟨136, true, (157499/500000)⟩, ⟨45, true, (173709/500000)⟩, ⟨34, true, (610123/1000000)⟩, ⟨157, true, (157257/500000)⟩, ⟨46, true, (31607/200000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 31, 32, 35, 39, 42, 43, 45, 46, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 73, [40, 6, 39, 7, 21], ⟨457, true, (170349/1000000)⟩⟩, ⟨.polynomial 87, [40, 33, 20, 26, 15], ⟨17, true, (58877/250000)⟩⟩, ⟨.polynomial 61, [24, 42, 34, 26, 37, 28, 32], ⟨367, true, (66889/500000)⟩⟩, ⟨.polynomial 95, [6, 43, 35, 26, 28, 29, 33], ⟨567, true, (19967/125000)⟩⟩, ⟨.polynomial 19, [12, 23, 26, 43, 40, 2, 20], ⟨37, true, (162459/500000)⟩⟩, ⟨.polynomial 96, [7, 45, 20, 44, 38, 24, 26], ⟨456, true, (97087/1000000)⟩⟩, ⟨.polynomial 80, [29, 40, 39, 10, 16, 42, 35], ⟨346, true, (65361/500000)⟩⟩, ⟨.polynomial 23, [48, 1, 19, 45, 20, 0, 34], ⟨46, true, (41293/250000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (41293/250000)⟩, ⟨346, true, (65361/500000)⟩, ⟨456, true, (97087/1000000)⟩, ⟨37, true, (162459/500000)⟩, ⟨567, true, (19967/125000)⟩, ⟨367, true, (66889/500000)⟩, ⟨17, true, (58877/250000)⟩, ⟨457, true, (170349/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 24, [20, 40, 44, 6, 28, 43, 19], ⟨157, true, (84651/250000)⟩⟩, ⟨.polynomial 89, [9, 48, 46], ⟨25, true, (7899/25000)⟩⟩, ⟨.polynomial 82, [14, 2, 3], ⟨34, true, (321227/500000)⟩⟩, ⟨.polynomial 27, [15, 31, 47], ⟨35, true, (82901/100000)⟩⟩, ⟨.polynomial 64, [4, 30, 29], ⟨45, false, (209161/500000)⟩⟩, ⟨.polynomial 29, [53, 52, 12], ⟨45, true, (356349/1000000)⟩⟩, ⟨.polynomial 83, [23, 12, 5], ⟨15, true, (426289/1000000)⟩⟩, ⟨.polynomial 97, [13, 34, 47], ⟨16, true, (227949/500000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (227949/500000)⟩, ⟨15, true, (426289/1000000)⟩, ⟨45, true, (356349/1000000)⟩, ⟨45, false, (209161/500000)⟩, ⟨35, true, (82901/100000)⟩, ⟨34, true, (321227/500000)⟩, ⟨25, true, (7899/25000)⟩, ⟨157, true, (84651/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨16, true, (227949/500000)⟩, ⟨15, true, (426289/1000000)⟩, ⟨45, true, (356349/1000000)⟩, ⟨45, false, (209161/500000)⟩, ⟨35, true, (82901/100000)⟩, ⟨34, true, (321227/500000)⟩, ⟨25, true, (7899/25000)⟩, ⟨346, true, (65361/500000)⟩, ⟨37, true, (162459/500000)⟩, ⟨567, true, (19967/125000)⟩, ⟨367, true, (66889/500000)⟩, ⟨27, true, (3249/25000)⟩, ⟨236, true, (61581/250000)⟩, ⟨156, true, (20573/50000)⟩, ⟨36, true, (1083/3125)⟩, ⟨345, true, (65639/500000)⟩, ⟨56, true, (7789/20000)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 16, 17, 19, 20, 21, 36, 44, 47, 48, 51, 52, 54, 55, 56] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 36, [21, 10, 9], ⟨357, true, (193257/500000)⟩⟩, ⟨.polynomial 37, [21, 11, 20], ⟨136, true, (159889/500000)⟩⟩, ⟨.polynomial 90, [3], ⟨13, true, (426289/1000000)⟩⟩, ⟨.polynomial 42, [18], ⟨135, false, (434361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [22, 25, 20, 18, 1, 0], ⟨136, false, (345319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [23, 4, 28, 13, 7, 20], ⟨457, true, (171071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [9, 0, 29, 30, 11, 10], ⟨37, true, (327131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [24, 14, 29, 19, 13, 11, 9], ⟨56, true, (6302/15625)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (6302/15625)⟩, ⟨37, true, (327131/1000000)⟩, ⟨457, true, (171071/1000000)⟩, ⟨136, false, (345319/1000000)⟩, ⟨135, false, (434361/500000)⟩, ⟨13, true, (426289/1000000)⟩, ⟨136, true, (159889/500000)⟩, ⟨357, true, (193257/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [25, 15, 30, 20, 19, 1, 32], ⟨67, true, (2083/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [5, 22, 7, 30, 5], ⟨156, false, (56993/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [5, 29, 20, 30, 7, 10], ⟨17, true, (237587/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,6, false⟩, [6, 30, 21, 31, 32, 1], ⟨567, false, (5791/31250)⟩⟩, ⟨.polynomial 1, [30, 4, 33], ⟨36, false, (380167/1000000)⟩⟩, ⟨.polynomial 50, [2, 4, 32], ⟨16, true, (463899/1000000)⟩⟩, ⟨.polynomial 59, [6, 12, 0, 35, 4], ⟨36, true, (188749/500000)⟩⟩, ⟨.polynomial 59, [2, 5, 7, 13, 36], ⟨16, false, (59623/125000)⟩⟩]
def state49 : List Endpoint := [⟨16, false, (59623/125000)⟩, ⟨36, true, (188749/500000)⟩, ⟨16, true, (463899/1000000)⟩, ⟨36, false, (380167/1000000)⟩, ⟨567, false, (5791/31250)⟩, ⟨17, true, (237587/1000000)⟩, ⟨156, false, (56993/125000)⟩, ⟨67, true, (2083/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨16, false, (59623/125000)⟩, ⟨36, true, (188749/500000)⟩, ⟨36, false, (380167/1000000)⟩, ⟨567, false, (5791/31250)⟩, ⟨67, true, (2083/15625)⟩, ⟨56, true, (6302/15625)⟩, ⟨136, true, (159889/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 3, 4, 7, 8, 14, 35, 37] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 98, [2, 3, 4, 8, 5], ⟨367, false, (35983/250000)⟩⟩, ⟨.polynomial 99, [2, 8, 5, 7, 0], ⟨16, true, (540099/1000000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (540099/1000000)⟩, ⟨367, false, (35983/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact false_of_endpoints (index := areaIndex (0,1,6))
    (l := 0) (u := 2) (low := (540099/1000000)) (high := (59623/125000))
    hstate50 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppp
