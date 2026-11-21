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

/-! The scalar contradiction of the RE/HA route BoundsRmmmpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmppm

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

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb12 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht4 (by rfl)
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨458, false, (9702409/25100000)⟩, ⟨145, false, (232507/500000)⟩, ⟨136, false, (5083733618019269/7875125000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (6582772851/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (9702409/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((9702409/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (5083733618019269/7875125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((5083733618019269/7875125000000000))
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
    cap_seed hs (3,4,5) true (7270261383/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7270261383/15625000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41186462732701/62750000000000))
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
    cap_seed hs (0,3,4) true (6582772851/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6582772851/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8354738617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8354738617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (67073863/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-67073863/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21547838481427/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21547838481427/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.2
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 29, 24], ⟨346, false, (279297/1000000)⟩⟩, ⟨.polynomial 1, [4, 33, 29], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [60, 36, 54, 47, 18], ⟨235, true, (209427/1000000)⟩⟩, ⟨.polynomial 3, [56, 32, 55, 35, 7], ⟨36, true, (175457/1000000)⟩⟩, ⟨.polynomial 4, [46, 36, 45, 37, 15], ⟨146, true, (86589/500000)⟩⟩, ⟨.polynomial 5, [39, 25, 35, 27, 6], ⟨359, true, (32547/200000)⟩⟩, ⟨.polynomial 6, [36, 1, 34, 31, 9], ⟨156, true, (453/3125)⟩⟩, ⟨.polynomial 7, [40, 26, 34, 2, 9], ⟨147, true, (124929/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (124929/1000000)⟩, ⟨156, true, (453/3125)⟩, ⟨359, true, (32547/200000)⟩, ⟨146, true, (86589/500000)⟩, ⟨36, true, (175457/1000000)⟩, ⟨235, true, (209427/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨346, false, (279297/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 27, 35, 1, 10], ⟨157, true, (19583/200000)⟩⟩, ⟨.polynomial 9, [50, 37, 46, 41, 7], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [34, 68, 39, 67, 42, 66, 14], ⟨26, true, (21839/200000)⟩⟩, ⟨.polynomial 11, [8, 3, 50, 44, 55, 36, 18], ⟨357, true, (116591/1000000)⟩⟩, ⟨.polynomial 12, [70, 36, 64, 53, 68, 44, 22], ⟨46, true, (55977/500000)⟩⟩, ⟨.polynomial 13, [9, 0, 45], ⟨34, true, (380411/1000000)⟩⟩, ⟨.polynomial 14, [4, 55, 46], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (288863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (288863/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨34, true, (380411/1000000)⟩, ⟨46, true, (55977/500000)⟩, ⟨357, true, (116591/1000000)⟩, ⟨26, true, (21839/200000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (19583/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 17, [51], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [32, 41, 68, 69, 4, 70], ⟨37, true, (129627/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [33, 42, 69, 70, 31, 19], ⟨478, false, (74297/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [33, 12, 68, 71, 78, 5, 4], ⟨237, true, (141381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [34, 13, 69, 72, 10, 62, 58], ⟨267, true, (118659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [34, 43, 68, 9, 80, 7, 65], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 55, 64, 0, 77, 4, 74], ⟨67, true, (98161/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (98161/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨267, true, (118659/1000000)⟩, ⟨237, true, (141381/1000000)⟩, ⟨478, false, (74297/125000)⟩, ⟨37, true, (129627/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [35, 56, 65, 1, 33, 31], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [36, 57, 66, 2, 33, 31], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 58, 67, 3, 10, 29], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [38, 59, 68, 4, 67, 57, 52], ⟨156, true, (212467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [39, 60, 69, 5, 66, 22, 50], ⟨569, true, (25807/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [34, 20, 65, 68, 6, 58, 57], ⟨367, true, (116799/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [35, 21, 66, 69, 71, 54, 25], ⟨467, true, (102023/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 50, 9, 67, 69, 51, 2], ⟨579, true, (121581/1000000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (121581/1000000)⟩, ⟨467, true, (102023/1000000)⟩, ⟨367, true, (116799/1000000)⟩, ⟨569, true, (25807/200000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (121581/1000000)⟩, ⟨467, true, (102023/1000000)⟩, ⟨367, true, (116799/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (98161/1000000)⟩, ⟨267, true, (118659/1000000)⟩, ⟨237, true, (141381/1000000)⟩, ⟨478, false, (74297/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨357, true, (116591/1000000)⟩, ⟨157, true, (19583/200000)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 23, 27, 31, 35, 36, 37, 39, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 79, 81, 82, 83, 87, 88, 89, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 27, 44, 8, 54, 51, 50], ⟨17, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [21, 34, 39, 42, 58, 57, 56], ⟨26, true, (146431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [22, 35, 40, 43, 15, 50, 48], ⟨126, true, (69801/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [22, 20, 40, 44, 29, 27], ⟨16, false, (327359/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 20, 40, 19, 61, 59, 58], ⟨27, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [9, 34, 7, 41, 48, 39, 38], ⟨457, true, (128431/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 35, 8, 42, 48, 23], ⟨147, true, (5479/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 36, 9, 43, 46, 10], ⟨157, true, (118019/1000000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (118019/1000000)⟩, ⟨147, true, (5479/40000)⟩, ⟨457, true, (128431/1000000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨126, true, (69801/200000)⟩, ⟨26, true, (146431/1000000)⟩, ⟨17, true, (29129/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [18, 36, 39, 9, 22, 17, 57], ⟨236, true, (8201/62500)⟩⟩, ⟨.polynomial 18, [64, 34], ⟨24, true, (22499/125000)⟩⟩, ⟨.polynomial 19, [5, 62, 55], ⟨25, true, (302991/1000000)⟩⟩, ⟨.polynomial 20, [10, 18, 40], ⟨16, true, (307677/1000000)⟩⟩, ⟨.polynomial 21, [3, 59, 53], ⟨234, true, (9913/31250)⟩⟩, ⟨.polynomial 22, [58, 57, 13], ⟨259, true, (307581/1000000)⟩⟩, ⟨.polynomial 23, [50, 16, 43], ⟨136, true, (302799/1000000)⟩⟩, ⟨.polynomial 24, [16, 46, 43], ⟨478, true, (288023/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (288023/1000000)⟩, ⟨136, true, (302799/1000000)⟩, ⟨259, true, (307581/1000000)⟩, ⟨234, true, (9913/31250)⟩, ⟨16, true, (307677/1000000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨24, true, (22499/125000)⟩, ⟨236, true, (8201/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 25, [3, 1, 29, 57, 35], ⟨236, true, (140237/1000000)⟩⟩, ⟨.polynomial 5, [60, 47, 56, 49, 29], ⟨359, true, (247301/1000000)⟩⟩, ⟨.polynomial 26, [31, 11, 66, 54, 37], ⟨127, true, (50953/500000)⟩⟩, ⟨.polynomial 27, [6, 18, 61, 14, 32, 72, 41], ⟨37, true, (3309/20000)⟩⟩, ⟨.polynomial 28, [7, 12, 62, 65, 33, 14, 42], ⟨357, true, (6347/40000)⟩⟩, ⟨.polynomial 14, [4, 68, 62], ⟨234, true, (326237/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (326237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 16, 22, 76, 21, 70, 20], ⟨267, true, (67169/500000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (67169/500000)⟩, ⟨123, true, (326237/1000000)⟩, ⟨234, true, (326237/1000000)⟩, ⟨357, true, (6347/40000)⟩, ⟨37, true, (3309/20000)⟩, ⟨127, true, (50953/500000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨236, true, (140237/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 65, 71, 7, 19, 4, 77], ⟨67, true, (106589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 66, 72, 8, 2, 44], ⟨136, false, (145877/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [49, 67, 73, 9, 12, 8, 58], ⟨569, true, (144979/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [48, 19, 8, 72, 10, 65, 12], ⟨367, true, (61679/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 57, 4, 9, 14, 58, 1], ⟨579, true, (127953/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 56, 73, 5, 83, 17, 79], ⟨17, true, (120141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [50, 63, 68, 71, 87, 20, 19], ⟨26, true, (76179/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [51, 64, 69, 72, 8, 79, 77], ⟨126, true, (185719/500000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (185719/500000)⟩, ⟨26, true, (76179/500000)⟩, ⟨17, true, (120141/1000000)⟩, ⟨579, true, (127953/1000000)⟩, ⟨367, true, (61679/500000)⟩, ⟨569, true, (144979/1000000)⟩, ⟨136, false, (145877/250000)⟩, ⟨67, true, (106589/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, true, (185719/500000)⟩, ⟨26, true, (76179/500000)⟩, ⟨17, true, (120141/1000000)⟩, ⟨579, true, (127953/1000000)⟩, ⟨367, true, (61679/500000)⟩, ⟨136, false, (145877/250000)⟩, ⟨67, true, (106589/1000000)⟩, ⟨123, true, (326237/1000000)⟩, ⟨234, true, (326237/1000000)⟩, ⟨357, true, (6347/40000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨136, true, (302799/1000000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨157, true, (118019/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 14, 16, 17, 21, 24, 28, 35, 37, 38, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 89] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [23, 21, 12, 43, 8, 7], ⟨236, true, (147319/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 15, 40, 10, 56, 14, 55], ⟨27, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 34, 6, 41, 9, 2], ⟨127, true, (27799/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [8, 35, 7, 42, 48, 40, 39], ⟨457, true, (64547/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 36, 8, 43, 48, 25], ⟨147, true, (138211/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 37, 9, 44, 46, 21], ⟨157, true, (29771/250000)⟩⟩, ⟨.polynomial 18, [19, 35], ⟨24, true, (19547/100000)⟩⟩, ⟨.polynomial 19, [5, 59, 54], ⟨25, true, (153043/500000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (153043/500000)⟩, ⟨24, true, (19547/100000)⟩, ⟨157, true, (29771/250000)⟩, ⟨147, true, (138211/1000000)⟩, ⟨457, true, (64547/500000)⟩, ⟨127, true, (27799/250000)⟩, ⟨27, true, (60043/500000)⟩, ⟨236, true, (147319/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [61, 60, 4], ⟨45, true, (157547/500000)⟩⟩, ⟨.polynomial 20, [11, 15, 41], ⟨16, true, (31973/100000)⟩⟩, ⟨.polynomial 21, [9, 59, 53], ⟨234, true, (333319/1000000)⟩⟩, ⟨.polynomial 22, [58, 57, 14], ⟨259, true, (313953/1000000)⟩⟩, ⟨.polynomial 23, [51, 16, 44], ⟨136, true, (154679/500000)⟩⟩, ⟨.polynomial 25, [2, 0, 20, 56, 36], ⟨236, true, (152259/1000000)⟩⟩, ⟨.polynomial 27, [3, 16, 58, 12, 21, 67, 40], ⟨37, true, (87693/500000)⟩⟩, ⟨.polynomial 28, [4, 9, 59, 62, 22, 11, 41], ⟨357, true, (41743/250000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (41743/250000)⟩, ⟨37, true, (87693/500000)⟩, ⟨236, true, (152259/1000000)⟩, ⟨136, true, (154679/500000)⟩, ⟨259, true, (313953/1000000)⟩, ⟨234, true, (333319/1000000)⟩, ⟨16, true, (31973/100000)⟩, ⟨45, true, (157547/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [2, 65, 59], ⟨234, true, (338259/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (338259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 13, 20, 71, 19, 67, 18], ⟨267, true, (34571/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [34, 51, 25, 21, 10, 56, 55], ⟨457, true, (129513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 63, 69, 6, 18, 5, 73], ⟨67, true, (4337/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 64, 70, 7, 3, 44], ⟨136, false, (290907/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [49, 65, 71, 8, 10, 32, 57], ⟨569, true, (145877/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [48, 17, 20, 70, 9, 63, 10], ⟨367, true, (12589/100000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (12589/100000)⟩, ⟨569, true, (145877/1000000)⟩, ⟨136, false, (290907/500000)⟩, ⟨67, true, (4337/40000)⟩, ⟨457, true, (129513/1000000)⟩, ⟨267, true, (34571/250000)⟩, ⟨123, true, (338259/1000000)⟩, ⟨234, true, (338259/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [42, 56, 5, 21, 12, 57, 1], ⟨579, true, (6479/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [42, 55, 71, 6, 79, 15, 76], ⟨17, true, (24333/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [50, 62, 66, 69, 81, 19, 18], ⟨26, true, (15607/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [51, 63, 67, 70, 9, 77, 75], ⟨126, true, (75731/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [51, 49, 15, 71, 11, 10], ⟨236, true, (155279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 23, 68, 13, 84, 21, 83], ⟨27, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 62, 6, 69, 12, 2], ⟨127, true, (22919/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 63, 7, 70, 75, 52], ⟨147, true, (138613/1000000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (138613/1000000)⟩, ⟨127, true, (22919/200000)⟩, ⟨27, true, (24097/200000)⟩, ⟨236, true, (155279/1000000)⟩, ⟨126, true, (75731/200000)⟩, ⟨26, true, (15607/100000)⟩, ⟨17, true, (24333/200000)⟩, ⟨579, true, (6479/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 64, 8, 71, 73, 48], ⟨157, true, (119431/1000000)⟩⟩, ⟨.polynomial 18, [25, 62], ⟨24, true, (98733/500000)⟩⟩, ⟨.polynomial 19, [4, 86, 81], ⟨25, true, (61297/200000)⟩⟩, ⟨.polynomial 29, [88, 87, 15], ⟨45, true, (315513/1000000)⟩⟩, ⟨.polynomial 20, [10, 15, 68], ⟨16, true, (32309/100000)⟩⟩, ⟨.polynomial 21, [8, 86, 80], ⟨234, true, (341279/1000000)⟩⟩, ⟨.polynomial 22, [85, 84, 13], ⟨259, true, (15779/50000)⟩⟩, ⟨.polynomial 23, [78, 15, 71], ⟨136, true, (31189/100000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (31189/100000)⟩, ⟨259, true, (15779/50000)⟩, ⟨234, true, (341279/1000000)⟩, ⟨16, true, (32309/100000)⟩, ⟨45, true, (315513/1000000)⟩, ⟨25, true, (61297/200000)⟩, ⟨24, true, (98733/500000)⟩, ⟨157, true, (119431/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨136, true, (31189/100000)⟩, ⟨259, true, (15779/50000)⟩, ⟨234, true, (341279/1000000)⟩, ⟨16, true, (32309/100000)⟩, ⟨45, true, (315513/1000000)⟩, ⟨25, true, (61297/200000)⟩, ⟨24, true, (98733/500000)⟩, ⟨157, true, (119431/1000000)⟩, ⟨147, true, (138613/1000000)⟩, ⟨127, true, (22919/200000)⟩, ⟨27, true, (24097/200000)⟩, ⟨126, true, (75731/200000)⟩, ⟨26, true, (15607/100000)⟩, ⟨17, true, (24333/200000)⟩, ⟨67, true, (4337/40000)⟩, ⟨457, true, (129513/1000000)⟩, ⟨123, true, (338259/1000000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 20, 22, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [2, 0, 16, 47, 27], ⟨236, true, (15733/100000)⟩⟩, ⟨.polynomial 27, [3, 14, 49, 11, 17, 58, 31], ⟨37, true, (89331/500000)⟩⟩, ⟨.polynomial 28, [4, 9, 50, 53, 18, 17, 32], ⟨357, true, (170121/1000000)⟩⟩, ⟨.polynomial 14, [2, 56, 50], ⟨234, true, (34333/100000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (34333/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [37, 13, 18, 62, 17, 58, 16], ⟨267, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [25, 42, 20, 19, 10, 47, 46], ⟨457, true, (129659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 54, 60, 6, 17, 5, 64], ⟨67, true, (108943/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (108943/1000000)⟩, ⟨457, true, (129659/1000000)⟩, ⟨267, true, (13989/100000)⟩, ⟨123, true, (34333/100000)⟩, ⟨234, true, (34333/100000)⟩, ⟨357, true, (170121/1000000)⟩, ⟨37, true, (89331/500000)⟩, ⟨236, true, (15733/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [39, 55, 61, 7, 3, 35], ⟨136, false, (5811/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [40, 56, 62, 8, 10, 26, 48], ⟨569, true, (73053/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [39, 17, 19, 61, 9, 54, 10], ⟨367, true, (31733/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [33, 47, 5, 20, 12, 48, 1], ⟨579, true, (65037/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 46, 62, 6, 70, 15, 67], ⟨17, true, (12209/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [41, 53, 57, 60, 72, 19, 18], ⟨26, true, (156549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [42, 54, 58, 61, 9, 68, 66], ⟨126, true, (381699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [42, 40, 15, 62, 11, 10], ⟨236, true, (79299/500000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (79299/500000)⟩, ⟨126, true, (381699/1000000)⟩, ⟨26, true, (156549/1000000)⟩, ⟨17, true, (12209/100000)⟩, ⟨579, true, (65037/500000)⟩, ⟨367, true, (31733/250000)⟩, ⟨569, true, (73053/500000)⟩, ⟨136, false, (5811/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 23, 59, 13, 75, 21, 74], ⟨27, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 53, 6, 60, 12, 2], ⟨127, true, (58017/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 54, 7, 61, 66, 43], ⟨147, true, (4337/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 55, 8, 62, 64, 39], ⟨157, true, (59789/500000)⟩⟩, ⟨.polynomial 18, [25, 53], ⟨24, true, (49431/250000)⟩⟩, ⟨.polynomial 19, [4, 77, 72], ⟨25, true, (38317/125000)⟩⟩, ⟨.polynomial 29, [79, 78, 15], ⟨45, true, (315659/1000000)⟩⟩, ⟨.polynomial 20, [10, 15, 59], ⟨16, true, (324033/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (324033/1000000)⟩, ⟨45, true, (315659/1000000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (49431/250000)⟩, ⟨157, true, (59789/500000)⟩, ⟨147, true, (4337/31250)⟩, ⟨127, true, (58017/500000)⟩, ⟨27, true, (15067/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [8, 77, 71], ⟨234, true, (172299/500000)⟩⟩, ⟨.polynomial 22, [76, 75, 13], ⟨259, true, (158037/500000)⟩⟩, ⟨.polynomial 23, [69, 15, 62], ⟨136, true, (78233/250000)⟩⟩, ⟨.polynomial 25, [2, 0, 22, 74, 54], ⟨236, true, (159459/1000000)⟩⟩, ⟨.polynomial 27, [3, 15, 76, 11, 23, 85, 58], ⟨37, true, (44967/250000)⟩⟩, ⟨.polynomial 28, [4, 9, 77, 80, 24, 22, 59], ⟨357, true, (171437/1000000)⟩⟩, ⟨.polynomial 14, [2, 83, 77], ⟨234, true, (345459/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (345459/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (345459/1000000)⟩, ⟨234, true, (345459/1000000)⟩, ⟨357, true, (171437/1000000)⟩, ⟨37, true, (44967/250000)⟩, ⟨236, true, (159459/1000000)⟩, ⟨136, true, (78233/250000)⟩, ⟨259, true, (158037/500000)⟩, ⟨234, true, (172299/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 13, 19, 89, 18, 85, 17], ⟨267, true, (140369/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [52, 69, 25, 20, 10, 74, 73], ⟨457, true, (129703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 81, 87, 6, 17, 5, 91], ⟨67, true, (341/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [66, 82, 88, 7, 3, 62], ⟨136, false, (363/625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 83, 89, 8, 10, 53, 75], ⟨569, true, (2284/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [66, 17, 19, 88, 9, 81, 10], ⟨367, true, (127369/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [60, 74, 5, 20, 12, 75, 1], ⟨579, true, (26051/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [60, 73, 89, 6, 97, 15, 94], ⟨17, true, (122209/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (122209/1000000)⟩, ⟨579, true, (26051/200000)⟩, ⟨367, true, (127369/1000000)⟩, ⟨569, true, (2284/15625)⟩, ⟨136, false, (363/625)⟩, ⟨67, true, (341/3125)⟩, ⟨457, true, (129703/1000000)⟩, ⟨267, true, (140369/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (122209/1000000)⟩, ⟨579, true, (26051/200000)⟩, ⟨367, true, (127369/1000000)⟩, ⟨136, false, (363/625)⟩, ⟨67, true, (341/3125)⟩, ⟨457, true, (129703/1000000)⟩, ⟨123, true, (345459/1000000)⟩, ⟨234, true, (345459/1000000)⟩, ⟨357, true, (171437/1000000)⟩, ⟨136, true, (78233/250000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (49431/250000)⟩, ⟨157, true, (59789/500000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 8, 9, 10, 13, 18, 19, 20, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [24, 36, 40, 43, 55, 11, 10], ⟨26, true, (156611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [25, 37, 41, 44, 7, 51, 49], ⟨126, true, (382249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [25, 23, 11, 45, 9, 8], ⟨236, true, (19999/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 15, 42, 11, 58, 13, 57], ⟨27, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 36, 6, 43, 10, 2], ⟨127, true, (116523/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 37, 7, 44, 49, 26], ⟨147, true, (27771/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 38, 8, 45, 47, 22], ⟨157, true, (119639/1000000)⟩⟩, ⟨.polynomial 18, [17, 36], ⟨24, true, (197757/1000000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (197757/1000000)⟩, ⟨157, true, (119639/1000000)⟩, ⟨147, true, (27771/200000)⟩, ⟨127, true, (116523/1000000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨236, true, (19999/125000)⟩, ⟨126, true, (382249/1000000)⟩, ⟨26, true, (156611/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [4, 60, 55], ⟨25, true, (306543/1000000)⟩⟩, ⟨.polynomial 29, [62, 61, 14], ⟨45, true, (315703/1000000)⟩⟩, ⟨.polynomial 20, [10, 14, 42], ⟨16, true, (324329/1000000)⟩⟩, ⟨.polynomial 21, [8, 60, 54], ⟨234, true, (43249/125000)⟩⟩, ⟨.polynomial 22, [59, 58, 13], ⟨259, true, (63251/200000)⟩⟩, ⟨.polynomial 23, [52, 15, 45], ⟨136, true, (313369/1000000)⟩⟩, ⟨.polynomial 25, [2, 0, 20, 57, 37], ⟨236, true, (32071/200000)⟩⟩, ⟨.polynomial 27, [3, 15, 59, 11, 21, 68, 41], ⟨37, true, (180341/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (180341/1000000)⟩, ⟨236, true, (32071/200000)⟩, ⟨136, true, (313369/1000000)⟩, ⟨259, true, (63251/200000)⟩, ⟨234, true, (43249/125000)⟩, ⟨16, true, (324329/1000000)⟩, ⟨45, true, (315703/1000000)⟩, ⟨25, true, (306543/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [4, 9, 60, 63, 22, 21, 42], ⟨357, true, (10749/62500)⟩⟩, ⟨.polynomial 14, [2, 66, 60], ⟨234, true, (69271/200000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (69271/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 13, 19, 72, 18, 68, 17], ⟨267, true, (70227/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [35, 52, 24, 20, 10, 57, 56], ⟨457, true, (64859/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 64, 70, 6, 17, 5, 74], ⟨67, true, (27297/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 65, 71, 7, 3, 45], ⟨136, false, (580673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [50, 66, 72, 8, 10, 36, 58], ⟨569, true, (146201/1000000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (146201/1000000)⟩, ⟨136, false, (580673/1000000)⟩, ⟨67, true, (27297/250000)⟩, ⟨457, true, (64859/500000)⟩, ⟨267, true, (70227/500000)⟩, ⟨123, true, (69271/200000)⟩, ⟨234, true, (69271/200000)⟩, ⟨357, true, (10749/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 17, 19, 71, 9, 64, 10], ⟨367, true, (127553/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 57, 5, 20, 12, 58, 1], ⟨579, true, (65159/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [43, 56, 72, 6, 80, 15, 77], ⟨17, true, (122247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [51, 63, 67, 70, 82, 19, 18], ⟨26, true, (156619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [52, 64, 68, 71, 9, 78, 76], ⟨126, true, (95607/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [52, 50, 15, 72, 11, 10], ⟨236, true, (8029/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 23, 69, 13, 85, 21, 84], ⟨27, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 63, 6, 70, 12, 2], ⟨127, true, (116721/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (116721/1000000)⟩, ⟨27, true, (3767/31250)⟩, ⟨236, true, (8029/50000)⟩, ⟨126, true, (95607/250000)⟩, ⟨26, true, (156619/1000000)⟩, ⟨17, true, (122247/1000000)⟩, ⟨579, true, (65159/500000)⟩, ⟨367, true, (127553/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, true, (116721/1000000)⟩, ⟨27, true, (3767/31250)⟩, ⟨236, true, (8029/50000)⟩, ⟨126, true, (95607/250000)⟩, ⟨26, true, (156619/1000000)⟩, ⟨17, true, (122247/1000000)⟩, ⟨579, true, (65159/500000)⟩, ⟨367, true, (127553/1000000)⟩, ⟨136, false, (580673/1000000)⟩, ⟨67, true, (27297/250000)⟩, ⟨457, true, (64859/500000)⟩, ⟨123, true, (69271/200000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 23, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 32, 7, 39, 44, 21], ⟨147, true, (69443/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 33, 8, 40, 42, 17], ⟨157, true, (59833/500000)⟩⟩, ⟨.polynomial 18, [14, 31], ⟨24, true, (197761/1000000)⟩⟩, ⟨.polynomial 19, [4, 55, 50], ⟨25, true, (19159/62500)⟩⟩, ⟨.polynomial 29, [57, 56, 14], ⟨45, true, (157859/500000)⟩⟩, ⟨.polynomial 20, [10, 14, 37], ⟨16, true, (64887/200000)⟩⟩, ⟨.polynomial 21, [8, 55, 49], ⟨234, true, (17329/50000)⟩⟩, ⟨.polynomial 22, [54, 53, 13], ⟨259, true, (158159/500000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (158159/500000)⟩, ⟨234, true, (17329/50000)⟩, ⟨16, true, (64887/200000)⟩, ⟨45, true, (157859/500000)⟩, ⟨25, true, (19159/62500)⟩, ⟨24, true, (197761/1000000)⟩, ⟨157, true, (59833/500000)⟩, ⟨147, true, (69443/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [47, 15, 40], ⟨136, true, (313553/1000000)⟩⟩, ⟨.polynomial 25, [2, 0, 20, 52, 32], ⟨236, true, (160733/1000000)⟩⟩, ⟨.polynomial 27, [3, 15, 54, 11, 21, 63, 36], ⟨37, true, (180533/1000000)⟩⟩, ⟨.polynomial 14, [1, 60, 54], ⟨234, true, (346733/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (346733/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [41, 12, 18, 66, 17, 62, 16], ⟨267, true, (439/3125)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [29, 46, 23, 19, 9, 51, 50], ⟨457, true, (129723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 58, 64, 5, 16, 4, 68], ⟨67, true, (21843/200000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (21843/200000)⟩, ⟨457, true, (129723/1000000)⟩, ⟨267, true, (439/3125)⟩, ⟨123, true, (346733/1000000)⟩, ⟨234, true, (346733/1000000)⟩, ⟨37, true, (180533/1000000)⟩, ⟨236, true, (160733/1000000)⟩, ⟨136, true, (313553/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 59, 65, 6, 3, 39], ⟨136, false, (29031/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [44, 60, 66, 7, 9, 30, 52], ⟨569, true, (14621/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [43, 16, 18, 65, 8, 58, 9], ⟨367, true, (127631/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [37, 51, 5, 19, 11, 52, 1], ⟨579, true, (65171/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [37, 50, 66, 6, 74, 14, 71], ⟨17, true, (6113/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [45, 57, 61, 64, 76, 18, 17], ⟨26, true, (7831/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [46, 58, 62, 65, 9, 72, 70], ⟨126, true, (47813/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [46, 44, 14, 66, 11, 10], ⟨236, true, (40207/250000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (40207/250000)⟩, ⟨126, true, (47813/125000)⟩, ⟨26, true, (7831/50000)⟩, ⟨17, true, (6113/50000)⟩, ⟨579, true, (65171/500000)⟩, ⟨367, true, (127631/1000000)⟩, ⟨569, true, (14621/100000)⟩, ⟨136, false, (29031/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 56, 5, 63, 11, 1], ⟨127, true, (29201/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 57, 6, 64, 69, 46], ⟨147, true, (138899/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 58, 7, 65, 67, 42], ⟨157, true, (29919/250000)⟩⟩, ⟨.polynomial 29, [80, 79, 12], ⟨45, true, (315723/1000000)⟩⟩, ⟨.polynomial 20, [7, 12, 60], ⟨16, true, (12979/40000)⟩⟩, ⟨.polynomial 21, [5, 78, 72], ⟨234, true, (86707/250000)⟩⟩, ⟨.polynomial 22, [77, 76, 10], ⟨259, true, (158171/500000)⟩⟩, ⟨.polynomial 23, [70, 12, 63], ⟨136, true, (313631/1000000)⟩⟩]
def state25 : List Endpoint := [⟨136, true, (313631/1000000)⟩, ⟨259, true, (158171/500000)⟩, ⟨234, true, (86707/250000)⟩, ⟨16, true, (12979/40000)⟩, ⟨45, true, (315723/1000000)⟩, ⟨157, true, (29919/250000)⟩, ⟨147, true, (138899/1000000)⟩, ⟨127, true, (29201/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨136, true, (313631/1000000)⟩, ⟨259, true, (158171/500000)⟩, ⟨234, true, (86707/250000)⟩, ⟨16, true, (12979/40000)⟩, ⟨45, true, (315723/1000000)⟩, ⟨157, true, (29919/250000)⟩, ⟨147, true, (138899/1000000)⟩, ⟨127, true, (29201/250000)⟩, ⟨126, true, (47813/125000)⟩, ⟨26, true, (7831/50000)⟩, ⟨17, true, (6113/50000)⟩, ⟨67, true, (21843/200000)⟩, ⟨123, true, (346733/1000000)⟩, ⟨27, true, (3767/31250)⟩, ⟨359, true, (247301/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 19, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [2, 0, 12, 43, 24], ⟨236, true, (160893/1000000)⟩⟩, ⟨.polynomial 27, [3, 11, 45, 14, 13, 54, 28], ⟨37, true, (180613/1000000)⟩⟩, ⟨.polynomial 14, [1, 51, 45], ⟨234, true, (346893/1000000)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (346893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [33, 10, 14, 57, 13, 53, 12], ⟨267, true, (140491/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [21, 37, 16, 15, 9, 42, 41], ⟨457, true, (5189/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 49, 55, 5, 19, 4, 59], ⟨67, true, (54613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [35, 50, 56, 6, 3, 31], ⟨136, false, (580597/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, false, (580597/1000000)⟩, ⟨67, true, (54613/500000)⟩, ⟨457, true, (5189/40000)⟩, ⟨267, true, (140491/1000000)⟩, ⟨123, true, (346893/1000000)⟩, ⟨234, true, (346893/1000000)⟩, ⟨37, true, (180613/1000000)⟩, ⟨236, true, (160893/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [36, 51, 57, 7, 9, 22, 43], ⟨569, true, (73107/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [35, 14, 16, 56, 8, 49, 9], ⟨367, true, (127663/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [29, 42, 5, 17, 11, 43, 1], ⟨579, true, (8147/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [29, 41, 57, 6, 65, 14, 62], ⟨17, true, (24453/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [37, 48, 52, 55, 8, 62, 60], ⟨126, true, (47817/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [37, 35, 13, 56, 10, 9], ⟨236, true, (160933/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 46, 4, 53, 10, 1], ⟨127, true, (116839/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 47, 5, 54, 59, 37], ⟨147, true, (17363/125000)⟩⟩]
def state27 : List Endpoint := [⟨147, true, (17363/125000)⟩, ⟨127, true, (116839/1000000)⟩, ⟨236, true, (160933/1000000)⟩, ⟨126, true, (47817/125000)⟩, ⟨17, true, (24453/200000)⟩, ⟨579, true, (8147/62500)⟩, ⟨367, true, (127663/1000000)⟩, ⟨569, true, (73107/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 48, 6, 55, 57, 33], ⟨157, true, (119681/1000000)⟩⟩, ⟨.polynomial 29, [70, 69, 11], ⟨45, true, (12629/40000)⟩⟩, ⟨.polynomial 20, [6, 11, 50], ⟨16, true, (324491/1000000)⟩⟩, ⟨.polynomial 21, [5, 68, 62], ⟨234, true, (346933/1000000)⟩⟩, ⟨.polynomial 22, [67, 66, 9], ⟨259, true, (4943/15625)⟩⟩, ⟨.polynomial 23, [60, 11, 53], ⟨136, true, (313663/1000000)⟩⟩, ⟨.polynomial 25, [2, 0, 18, 65, 46], ⟨236, true, (503/3125)⟩⟩, ⟨.polynomial 27, [3, 11, 67, 36, 19, 76, 50], ⟨37, true, (180647/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (180647/1000000)⟩, ⟨236, true, (503/3125)⟩, ⟨136, true, (313663/1000000)⟩, ⟨259, true, (4943/15625)⟩, ⟨234, true, (346933/1000000)⟩, ⟨16, true, (324491/1000000)⟩, ⟨45, true, (12629/40000)⟩, ⟨157, true, (119681/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 14, [1, 73, 67], ⟨234, true, (4337/12500)⟩⟩, ⟨.polynomial 15, [0], ⟨123, true, (4337/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 10, 14, 79, 35, 75, 13], ⟨267, true, (8781/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [43, 59, 20, 15, 9, 64, 63], ⟨457, true, (64863/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 71, 77, 5, 41, 4, 81], ⟨67, true, (109231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 72, 78, 6, 3, 53], ⟨136, false, (145147/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [58, 73, 79, 7, 9, 44, 65], ⟨569, true, (29243/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 14, 16, 78, 6, 76, 75], ⟨347, true, (335549/1000000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (335549/1000000)⟩, ⟨569, true, (29243/200000)⟩, ⟨136, false, (145147/250000)⟩, ⟨67, true, (109231/1000000)⟩, ⟨457, true, (64863/500000)⟩, ⟨267, true, (8781/62500)⟩, ⟨123, true, (4337/12500)⟩, ⟨234, true, (4337/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨347, true, (335549/1000000)⟩, ⟨569, true, (29243/200000)⟩, ⟨136, false, (145147/250000)⟩, ⟨67, true, (109231/1000000)⟩, ⟨457, true, (64863/500000)⟩, ⟨267, true, (8781/62500)⟩, ⟨123, true, (4337/12500)⟩, ⟨234, true, (4337/12500)⟩, ⟨236, true, (503/3125)⟩, ⟨136, true, (313663/1000000)⟩, ⟨259, true, (4943/15625)⟩, ⟨16, true, (324491/1000000)⟩, ⟨157, true, (119681/1000000)⟩, ⟨127, true, (116839/1000000)⟩, ⟨26, true, (7831/50000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨346, false, (279297/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 17, 41, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [25, 12, 13, 43, 8, 36, 9], ⟨367, true, (127677/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 30, 6, 14, 11, 31, 2], ⟨579, true, (32589/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [19, 29, 44, 7, 51, 13, 49], ⟨17, true, (122267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [27, 35, 39, 42, 9, 49, 47], ⟨126, true, (382549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [27, 25, 13, 43, 11, 10], ⟨236, true, (160977/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 34, 4, 40, 11, 1], ⟨127, true, (58427/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [8, 35, 5, 41, 29, 28], ⟨347, false, (128087/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 36, 6, 42, 47, 28], ⟨147, true, (69453/500000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (69453/500000)⟩, ⟨347, false, (128087/200000)⟩, ⟨127, true, (58427/500000)⟩, ⟨236, true, (160977/1000000)⟩, ⟨126, true, (382549/1000000)⟩, ⟨17, true, (122267/1000000)⟩, ⟨579, true, (32589/250000)⟩, ⟨367, true, (127677/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 37, 7, 43, 45, 24], ⟨157, true, (119683/1000000)⟩⟩, ⟨.polynomial 30, [57, 6, 1], ⟨14, true, (354173/1000000)⟩⟩, ⟨.polynomial 20, [7, 13, 39], ⟨16, true, (162249/500000)⟩⟩, ⟨.polynomial 21, [6, 56, 50], ⟨234, true, (346977/1000000)⟩⟩, ⟨.polynomial 22, [55, 54, 10], ⟨259, true, (79089/250000)⟩⟩, ⟨.polynomial 23, [48, 12, 42], ⟨136, true, (313677/1000000)⟩⟩, ⟨.polynomial 25, [2, 0, 20, 53, 37], ⟨236, true, (160989/1000000)⟩⟩, ⟨.polynomial 31, [3, 50, 21, 15, 38], ⟨237, true, (84821/500000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (84821/500000)⟩, ⟨236, true, (160989/1000000)⟩, ⟨136, true, (313677/1000000)⟩, ⟨259, true, (79089/250000)⟩, ⟨234, true, (346977/1000000)⟩, ⟨16, true, (162249/500000)⟩, ⟨14, true, (354173/1000000)⟩, ⟨157, true, (119683/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [4, 49, 62, 57, 39], ⟨245, true, (43837/200000)⟩⟩, ⟨.polynomial 33, [0, 52, 21, 23, 60, 57, 36], ⟨247, true, (22527/125000)⟩⟩, ⟨.polynomial 34, [6, 46, 0, 52, 2, 49, 11], ⟨268, true, (10119/100000)⟩⟩, ⟨.polynomial 14, [4, 64, 58], ⟨234, true, (346989/1000000)⟩⟩, ⟨.polynomial 35, [65, 1, 51], ⟨248, true, (28719/100000)⟩⟩, ⟨.polynomial 15, [1], ⟨123, true, (346989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 14, 19, 70, 36, 67, 18], ⟨267, true, (140497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 14, 17, 66, 3, 64, 63], ⟨347, true, (335553/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (335553/1000000)⟩, ⟨267, true, (140497/1000000)⟩, ⟨123, true, (346989/1000000)⟩, ⟨248, true, (28719/100000)⟩, ⟨234, true, (346989/1000000)⟩, ⟨268, true, (10119/100000)⟩, ⟨247, true, (22527/125000)⟩, ⟨245, true, (43837/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, true, (335553/1000000)⟩, ⟨267, true, (140497/1000000)⟩, ⟨123, true, (346989/1000000)⟩, ⟨248, true, (28719/100000)⟩, ⟨234, true, (346989/1000000)⟩, ⟨136, true, (313677/1000000)⟩, ⟨259, true, (79089/250000)⟩, ⟨16, true, (162249/500000)⟩, ⟨14, true, (354173/1000000)⟩, ⟨478, true, (288023/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 10, 11, 13, 14, 39, 41, 44, 45, 47, 51, 53, 54, 60, 62, 63, 64, 66, 69, 71, 72, 73] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 14, 21, 1, 25, 7, 23], ⟨17, true, (30567/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [14, 13, 6, 20, 5, 3], ⟨236, true, (40249/250000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (40249/250000)⟩, ⟨17, true, (30567/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-354173/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-28719/100000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-79089/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-40249/250000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-162249/500000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-288023/1000000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-30567/250000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-335553/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor20 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (354173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((354173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (28719/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((28719/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (79089/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((79089/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (40249/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((40249/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (162249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((162249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (288023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((288023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (30567/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((30567/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (335553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((335553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation19.terms (by simpa [CoordinateRelation19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((628621/1000000),(220/251)), ((213809/1000000),(161721/250000)), ((43301/200000),(297111/500000)), ((61153/200000),(713673/1000000)), ((17679/25000),1), ((31/251),(508881/1000000)), ((31/251),(560139/1000000)), ((17679/25000),1)]

def box0 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((267687/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((20641/50000),(220/251)), ((213809/1000000),(161721/250000)), ((31/251),(629477/1000000)), ((133663/500000),(184509/250000)), ((176523/250000),1), ((31/251),(548837/1000000)), ((31/251),(560139/1000000)), ((141323/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(261161/500000)⟩, ⟨1,11,false,(548837/1000000)⟩, ⟨2,12,false,(560139/1000000)⟩, ⟨3,10,true,(176523/250000)⟩, ⟨4,3,true,(267687/500000)⟩, ⟨5,13,true,(141323/200000)⟩, ⟨6,7,true,(213809/1000000)⟩, ⟨7,0,false,(15821/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((267687/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((443419/1000000),(220/251)), ((213809/1000000),(161721/250000)), ((162377/1000000),(119531/200000)), ((283383/1000000),(727853/1000000)), ((176523/250000),1), ((31/251),(273943/500000)), ((31/251),(560139/1000000)), ((141323/200000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(430947/1000000)⟩, ⟨8,8,false,(308747/500000)⟩, ⟨8,11,false,(273943/500000)⟩, ⟨9,8,true,(162377/1000000)⟩, ⟨10,8,false,(119531/200000)⟩, ⟨11,9,false,(727853/1000000)⟩, ⟨12,9,true,(283383/1000000)⟩, ⟨13,6,true,(443419/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((267687/500000),(220/251)), ((535621/1000000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((627507/1000000),(220/251)), ((213809/1000000),(161721/250000)), ((43301/200000),(119531/200000)), ((283383/1000000),(727853/1000000)), ((176737/250000),1), ((31/251),(273943/500000)), ((31/251),(560139/1000000)), ((141323/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(43301/200000)⟩, ⟨15,6,true,(627507/1000000)⟩, ⟨16,5,true,(267687/500000)⟩, ⟨17,2,true,(267493/500000)⟩, ⟨18,4,true,(267687/500000)⟩, ⟨19,2,true,(267687/500000)⟩, ⟨3,10,true,(176737/250000)⟩, ⟨20,3,true,(535621/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((267687/500000),(220/251)), ((535621/1000000),(220/251)), ((535621/1000000),(220/251)), ((535621/1000000),(220/251)), ((314187/500000),(220/251)), ((213809/1000000),(161721/250000)), ((43301/200000),(29811/50000)), ((30573/100000),(713673/1000000)), ((176737/250000),1), ((31/251),(508881/1000000)), ((31/251),(560139/1000000)), ((176737/250000),1)]
def cutGroup3 : List Cut := [⟨5,13,true,(176737/250000)⟩, ⟨8,11,false,(508881/1000000)⟩, ⟨10,8,false,(29811/50000)⟩, ⟨11,9,false,(713673/1000000)⟩, ⟨12,9,true,(30573/100000)⟩, ⟨15,6,true,(314187/500000)⟩, ⟨16,5,true,(535621/1000000)⟩, ⟨18,4,true,(535621/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535621/1000000),(220/251)), ((535779/1000000),(220/251)), ((535621/1000000),(220/251)), ((535779/1000000),(220/251)), ((628621/1000000),(220/251)), ((213809/1000000),(161721/250000)), ((43301/200000),(297111/500000)), ((61153/200000),(713673/1000000)), ((17679/25000),1), ((31/251),(508881/1000000)), ((31/251),(560139/1000000)), ((17679/25000),1)]
def cutGroup4 : List Cut := [⟨19,2,true,(535621/1000000)⟩, ⟨3,10,true,(17679/25000)⟩, ⟨20,3,true,(535779/1000000)⟩, ⟨5,13,true,(17679/25000)⟩, ⟨10,8,false,(297111/500000)⟩, ⟨12,9,true,(61153/200000)⟩, ⟨15,6,true,(628621/1000000)⟩, ⟨16,5,true,(535779/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨18,4,true,(535779/1000000)⟩, ⟨19,2,true,(535779/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-485615498091/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((103745779629/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2376007519/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-185370102629/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((3948986636413/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-1346027967/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7665222276841/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((58443/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((19130289/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10840738753041/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((540637095663/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨478, false, (29616111/50200000)⟩, ⟨145, false, (464221/1000000)⟩, ⟨136, false, (10162400638232659/15750250000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (5336873022641/7843750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (48803486379491/251000000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535779/1000000)⟩, ⟨34, true, (86442694347091/251000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10988896399/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (10162400638232659/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((10162400638232659/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164557305652909/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164557305652909/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (5336873022641/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((5336873022641/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (48803486379491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-48803486379491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86442694347091/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86442694347091/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86442694347091/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86442694347091/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10988896399/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10988896399/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    signed_clause hs C13.terms (by simpa [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.1
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.2
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 32, 28], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [58, 43, 55, 45, 17], ⟨123, true, (111367/1000000)⟩⟩, ⟨.polynomial 2, [54, 31, 53, 34, 6], ⟨36, true, (176329/1000000)⟩⟩, ⟨.polynomial 3, [45, 35, 44, 36, 14], ⟨146, true, (173289/1000000)⟩⟩, ⟨.polynomial 4, [38, 24, 34, 27, 5], ⟨359, true, (163229/1000000)⟩⟩, ⟨.polynomial 5, [38, 24, 32, 1, 7], ⟨147, true, (7813/62500)⟩⟩, ⟨.polynomial 6, [36, 25, 33, 27, 8], ⟨157, true, (421/4000)⟩⟩, ⟨.polynomial 7, [48, 35, 44, 39, 6], ⟨236, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (102863/1000000)⟩, ⟨157, true, (421/4000)⟩, ⟨147, true, (7813/62500)⟩, ⟨359, true, (163229/1000000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨36, true, (176329/1000000)⟩, ⟨123, true, (111367/1000000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [33, 65, 37, 64, 40, 63, 12], ⟨26, true, (27367/250000)⟩⟩, ⟨.polynomial 9, [66, 34, 60, 50, 64, 41, 19], ⟨46, true, (112117/1000000)⟩⟩, ⟨.polynomial 10, [54, 3, 43, 49, 8, 34, 17], ⟨357, true, (23791/200000)⟩⟩, ⟨.polynomial 11, [8, 1, 43], ⟨34, true, (190723/500000)⟩⟩, ⟨.polynomial 12, [4, 53, 44], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 14, [47], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 15, [49], ⟨135, false, (721/1000)⟩⟩]
def state1 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨34, true, (190723/500000)⟩, ⟨357, true, (23791/200000)⟩, ⟨46, true, (112117/1000000)⟩, ⟨26, true, (27367/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [30, 40, 65, 66, 4, 67], ⟨37, true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [30, 11, 64, 67, 74, 4, 3], ⟨237, true, (141381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [31, 12, 65, 68, 9, 59, 55], ⟨267, true, (59353/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [31, 41, 64, 9, 76, 6, 62], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 52, 61, 0, 73, 3, 70], ⟨67, true, (98229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [32, 53, 62, 1, 30, 28], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [33, 54, 63, 2, 30, 28], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 55, 64, 3, 9, 26], ⟨136, false, (23551/40000)⟩⟩]
def state2 : List Endpoint := [⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (98229/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨267, true, (59353/500000)⟩, ⟨237, true, (141381/1000000)⟩, ⟨37, true, (130111/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [35, 56, 65, 4, 64, 54, 50], ⟨156, true, (8509/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [36, 57, 66, 5, 63, 20, 48], ⟨569, true, (25821/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [31, 19, 62, 65, 6, 55, 54], ⟨367, true, (58507/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 20, 63, 66, 68, 52, 23], ⟨467, true, (25509/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 47, 9, 64, 66, 48, 2], ⟨579, true, (12159/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 46, 64, 10, 83, 77, 75], ⟨17, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [34, 55, 59, 62, 87, 86, 85], ⟨26, true, (73287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [35, 56, 60, 63, 17, 73, 71], ⟨126, true, (349453/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (349453/1000000)⟩, ⟨26, true, (73287/500000)⟩, ⟨17, true, (29129/250000)⟩, ⟨579, true, (12159/100000)⟩, ⟨467, true, (25509/250000)⟩, ⟨367, true, (58507/500000)⟩, ⟨569, true, (25821/200000)⟩, ⟨156, true, (8509/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (349453/1000000)⟩, ⟨26, true, (73287/500000)⟩, ⟨17, true, (29129/250000)⟩, ⟨579, true, (12159/100000)⟩, ⟨467, true, (25509/250000)⟩, ⟨367, true, (58507/500000)⟩, ⟨156, true, (8509/40000)⟩, ⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (98229/1000000)⟩, ⟨237, true, (141381/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨357, true, (23791/200000)⟩, ⟨157, true, (421/4000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 21, 25, 28, 32, 35, 36, 37, 39, 43, 45, 46, 47, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 78, 81, 82, 86, 87, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [20, 18, 37, 41, 27, 25], ⟨16, false, (654707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 18, 37, 17, 56, 55, 54], ⟨27, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [9, 32, 7, 38, 45, 37, 36], ⟨457, true, (64221/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 33, 8, 39, 45, 21], ⟨147, true, (4281/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 34, 9, 40, 43, 10], ⟨157, true, (11823/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [24, 34, 37, 9, 20, 16, 54], ⟨236, true, (131501/1000000)⟩⟩, ⟨.polynomial 16, [60, 32], ⟨24, true, (90053/500000)⟩⟩, ⟨.polynomial 17, [5, 58, 52], ⟨25, true, (302991/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (302991/1000000)⟩, ⟨24, true, (90053/500000)⟩, ⟨236, true, (131501/1000000)⟩, ⟨157, true, (11823/100000)⟩, ⟨147, true, (4281/31250)⟩, ⟨457, true, (64221/500000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨16, false, (654707/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 18, [10, 18, 38], ⟨16, true, (61549/200000)⟩⟩, ⟨.polynomial 19, [3, 56, 50], ⟨234, true, (317501/1000000)⟩⟩, ⟨.polynomial 20, [55, 54, 13], ⟨259, true, (30759/100000)⟩⟩, ⟨.polynomial 21, [47, 16, 41], ⟨136, true, (151507/500000)⟩⟩, ⟨.polynomial 22, [16, 44, 41], ⟨478, true, (72009/250000)⟩⟩, ⟨.polynomial 23, [3, 1, 27, 54, 33], ⟨236, true, (140413/1000000)⟩⟩, ⟨.polynomial 4, [57, 45, 53, 47, 27], ⟨359, true, (61907/250000)⟩⟩, ⟨.polynomial 24, [29, 11, 63, 51, 35], ⟨127, true, (25499/250000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (25499/250000)⟩, ⟨359, true, (61907/250000)⟩, ⟨236, true, (140413/1000000)⟩, ⟨478, true, (72009/250000)⟩, ⟨136, true, (151507/500000)⟩, ⟨259, true, (30759/100000)⟩, ⟨234, true, (317501/1000000)⟩, ⟨16, true, (61549/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 25, [6, 18, 58, 14, 30, 68, 39], ⟨37, true, (10343/62500)⟩⟩, ⟨.polynomial 10, [7, 12, 59, 62, 31, 14, 40], ⟨357, true, (79397/500000)⟩⟩, ⟨.polynomial 12, [4, 65, 59], ⟨234, true, (326413/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (326413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 16, 22, 72, 21, 67, 20], ⟨267, true, (6721/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 62, 68, 7, 19, 4, 73], ⟨67, true, (53297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 63, 69, 8, 2, 42], ⟨136, false, (583483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [47, 64, 70, 9, 12, 8, 56], ⟨569, true, (72513/500000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (72513/500000)⟩, ⟨136, false, (583483/1000000)⟩, ⟨67, true, (53297/500000)⟩, ⟨267, true, (6721/50000)⟩, ⟨123, true, (326413/1000000)⟩, ⟨234, true, (326413/1000000)⟩, ⟨357, true, (79397/500000)⟩, ⟨37, true, (10343/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 19, 8, 69, 10, 62, 12], ⟨367, true, (123419/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 55, 4, 9, 14, 56, 1], ⟨579, true, (127967/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 54, 70, 5, 79, 17, 76], ⟨17, true, (2403/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [48, 61, 65, 68, 82, 20, 19], ⟨26, true, (152519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [49, 62, 66, 69, 8, 76, 74], ⟨126, true, (185979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [49, 47, 17, 70, 10, 9], ⟨236, true, (73739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 25, 66, 12, 85, 22, 83], ⟨27, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 61, 6, 67, 11, 2], ⟨127, true, (111311/1000000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (111311/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨236, true, (73739/500000)⟩, ⟨126, true, (185979/500000)⟩, ⟨26, true, (152519/1000000)⟩, ⟨17, true, (2403/20000)⟩, ⟨579, true, (127967/1000000)⟩, ⟨367, true, (123419/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (111311/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨236, true, (73739/500000)⟩, ⟨126, true, (185979/500000)⟩, ⟨26, true, (152519/1000000)⟩, ⟨17, true, (2403/20000)⟩, ⟨579, true, (127967/1000000)⟩, ⟨367, true, (123419/1000000)⟩, ⟨136, false, (583483/1000000)⟩, ⟨67, true, (53297/500000)⟩, ⟨123, true, (326413/1000000)⟩, ⟨359, true, (61907/250000)⟩, ⟨478, true, (72009/250000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨16, false, (654707/1000000)⟩, ⟨156, true, (8509/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 17, 19, 24, 31, 38, 40, 41, 44, 50, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [8, 28, 7, 33, 39, 32, 31], ⟨457, true, (64549/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 29, 8, 34, 39, 20], ⟨147, true, (27647/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 30, 9, 35, 37, 17], ⟨157, true, (59651/500000)⟩⟩, ⟨.polynomial 16, [16, 29], ⟨24, true, (195593/1000000)⟩⟩, ⟨.polynomial 17, [5, 50, 45], ⟨25, true, (153043/500000)⟩⟩, ⟨.polynomial 26, [52, 51, 4], ⟨45, true, (157549/500000)⟩⟩, ⟨.polynomial 18, [11, 15, 34], ⟨16, true, (4996/15625)⟩⟩, ⟨.polynomial 19, [9, 50, 44], ⟨234, true, (166739/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (166739/500000)⟩, ⟨16, true, (4996/15625)⟩, ⟨45, true, (157549/500000)⟩, ⟨25, true, (153043/500000)⟩, ⟨24, true, (195593/1000000)⟩, ⟨157, true, (59651/500000)⟩, ⟨147, true, (27647/200000)⟩, ⟨457, true, (64549/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [49, 48, 14], ⟨259, true, (313967/1000000)⟩⟩, ⟨.polynomial 21, [42, 16, 37], ⟨136, true, (309419/1000000)⟩⟩, ⟨.polynomial 23, [2, 0, 20, 47, 30], ⟨236, true, (152357/1000000)⟩⟩, ⟨.polynomial 25, [3, 16, 49, 12, 21, 58, 34], ⟨37, true, (17543/100000)⟩⟩, ⟨.polynomial 10, [4, 9, 50, 53, 22, 11, 35], ⟨357, true, (2611/15625)⟩⟩, ⟨.polynomial 12, [2, 56, 50], ⟨234, true, (338357/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (338357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [40, 13, 20, 62, 19, 58, 18], ⟨267, true, (6919/50000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (6919/50000)⟩, ⟨123, true, (338357/1000000)⟩, ⟨234, true, (338357/1000000)⟩, ⟨357, true, (2611/15625)⟩, ⟨37, true, (17543/100000)⟩, ⟨236, true, (152357/1000000)⟩, ⟨136, true, (309419/1000000)⟩, ⟨259, true, (313967/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [30, 44, 25, 21, 10, 48, 47], ⟨457, true, (25903/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 54, 60, 6, 18, 5, 64], ⟨67, true, (6777/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [42, 55, 61, 7, 3, 38], ⟨136, false, (2909/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [43, 56, 62, 8, 10, 30, 49], ⟨569, true, (5837/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 17, 20, 61, 9, 54, 10], ⟨367, true, (62963/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [38, 49, 5, 21, 12, 50, 1], ⟨579, true, (129597/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [38, 49, 62, 6, 70, 15, 67], ⟨17, true, (121667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [44, 54, 57, 60, 72, 19, 18], ⟨26, true, (156241/1000000)⟩⟩]
def state10 : List Endpoint := [⟨26, true, (156241/1000000)⟩, ⟨17, true, (121667/1000000)⟩, ⟨579, true, (129597/1000000)⟩, ⟨367, true, (62963/500000)⟩, ⟨569, true, (5837/40000)⟩, ⟨136, false, (2909/5000)⟩, ⟨67, true, (6777/62500)⟩, ⟨457, true, (25903/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [45, 55, 58, 61, 9, 68, 66], ⟨126, true, (94779/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [45, 44, 15, 62, 11, 10], ⟨236, true, (155347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 23, 59, 13, 75, 21, 74], ⟨27, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 55, 6, 60, 12, 2], ⟨127, true, (114687/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 56, 7, 61, 66, 47], ⟨147, true, (27727/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 57, 8, 62, 64, 44], ⟨157, true, (119647/1000000)⟩⟩, ⟨.polynomial 16, [25, 56], ⟨24, true, (197591/1000000)⟩⟩, ⟨.polynomial 17, [4, 77, 72], ⟨25, true, (61297/200000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (61297/200000)⟩, ⟨24, true, (197591/1000000)⟩, ⟨157, true, (119647/1000000)⟩, ⟨147, true, (27727/200000)⟩, ⟨127, true, (114687/1000000)⟩, ⟨27, true, (24097/200000)⟩, ⟨236, true, (155347/1000000)⟩, ⟨126, true, (94779/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [79, 78, 15], ⟨45, true, (63103/200000)⟩⟩, ⟨.polynomial 18, [10, 15, 61], ⟨16, true, (323099/1000000)⟩⟩, ⟨.polynomial 19, [8, 77, 71], ⟨234, true, (341347/1000000)⟩⟩, ⟨.polynomial 20, [76, 75, 13], ⟨259, true, (315597/1000000)⟩⟩, ⟨.polynomial 21, [69, 15, 64], ⟨136, true, (155963/500000)⟩⟩, ⟨.polynomial 23, [2, 0, 22, 74, 57], ⟨236, true, (157379/1000000)⟩⟩, ⟨.polynomial 25, [3, 15, 76, 11, 23, 85, 61], ⟨37, true, (89341/500000)⟩⟩, ⟨.polynomial 10, [4, 9, 77, 80, 24, 22, 62], ⟨357, true, (170229/1000000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (170229/1000000)⟩, ⟨37, true, (89341/500000)⟩, ⟨236, true, (157379/1000000)⟩, ⟨136, true, (155963/500000)⟩, ⟨259, true, (315597/1000000)⟩, ⟨234, true, (341347/1000000)⟩, ⟨16, true, (323099/1000000)⟩, ⟨45, true, (63103/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (170229/1000000)⟩, ⟨37, true, (89341/500000)⟩, ⟨236, true, (157379/1000000)⟩, ⟨136, true, (155963/500000)⟩, ⟨259, true, (315597/1000000)⟩, ⟨16, true, (323099/1000000)⟩, ⟨45, true, (63103/200000)⟩, ⟨25, true, (61297/200000)⟩, ⟨24, true, (197591/1000000)⟩, ⟨157, true, (119647/1000000)⟩, ⟨147, true, (27727/200000)⟩, ⟨127, true, (114687/1000000)⟩, ⟨27, true, (24097/200000)⟩, ⟨126, true, (94779/250000)⟩, ⟨26, true, (156241/1000000)⟩, ⟨17, true, (121667/1000000)⟩, ⟨67, true, (6777/62500)⟩, ⟨359, true, (61907/250000)⟩, ⟨478, true, (72009/250000)⟩, ⟨16, false, (654707/1000000)⟩, ⟨156, true, (8509/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 22, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [2, 48, 42], ⟨234, true, (343379/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (343379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [32, 12, 17, 54, 16, 50, 15], ⟨267, true, (139981/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [22, 36, 19, 18, 9, 40, 39], ⟨457, true, (6483/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 46, 52, 6, 16, 5, 56], ⟨67, true, (54473/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 47, 53, 7, 3, 30], ⟨136, false, (581093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [35, 48, 54, 8, 10, 23, 41], ⟨569, true, (29231/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [34, 16, 18, 53, 9, 46, 10], ⟨367, true, (1587/12500)⟩⟩]
def state13 : List Endpoint := [⟨367, true, (1587/12500)⟩, ⟨569, true, (29231/200000)⟩, ⟨136, false, (581093/1000000)⟩, ⟨67, true, (54473/500000)⟩, ⟨457, true, (6483/50000)⟩, ⟨267, true, (139981/1000000)⟩, ⟨123, true, (343379/1000000)⟩, ⟨234, true, (343379/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [30, 41, 5, 19, 12, 42, 1], ⟨579, true, (130091/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [30, 41, 54, 6, 62, 14, 59], ⟨17, true, (122091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [36, 46, 49, 52, 64, 18, 17], ⟨26, true, (156721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [37, 47, 50, 53, 9, 60, 58], ⟨126, true, (191063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [37, 36, 15, 54, 11, 10], ⟨236, true, (31727/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 22, 51, 13, 67, 20, 66], ⟨27, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 47, 6, 52, 12, 2], ⟨127, true, (7257/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 48, 7, 53, 58, 39], ⟨147, true, (138803/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (138803/1000000)⟩, ⟨127, true, (7257/62500)⟩, ⟨27, true, (15067/125000)⟩, ⟨236, true, (31727/200000)⟩, ⟨126, true, (191063/500000)⟩, ⟨26, true, (156721/1000000)⟩, ⟨17, true, (122091/1000000)⟩, ⟨579, true, (130091/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 49, 8, 54, 56, 36], ⟨157, true, (7487/62500)⟩⟩, ⟨.polynomial 16, [24, 48], ⟨24, true, (24731/125000)⟩⟩, ⟨.polynomial 17, [4, 69, 64], ⟨25, true, (38317/125000)⟩⟩, ⟨.polynomial 26, [71, 70, 15], ⟨45, true, (15783/50000)⟩⟩, ⟨.polynomial 18, [10, 15, 53], ⟨16, true, (324037/1000000)⟩⟩, ⟨.polynomial 19, [8, 69, 63], ⟨234, true, (68927/200000)⟩⟩, ⟨.polynomial 20, [68, 67, 13], ⟨259, true, (316091/1000000)⟩⟩, ⟨.polynomial 21, [61, 15, 56], ⟨136, true, (978/3125)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (978/3125)⟩, ⟨259, true, (316091/1000000)⟩, ⟨234, true, (68927/200000)⟩, ⟨16, true, (324037/1000000)⟩, ⟨45, true, (15783/50000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (24731/125000)⟩, ⟨157, true, (7487/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [2, 0, 22, 66, 49], ⟨236, true, (159489/1000000)⟩⟩, ⟨.polynomial 25, [3, 15, 68, 11, 23, 77, 53], ⟨37, true, (179879/1000000)⟩⟩, ⟨.polynomial 10, [4, 9, 69, 72, 24, 22, 54], ⟨357, true, (85767/500000)⟩⟩, ⟨.polynomial 12, [2, 75, 69], ⟨234, true, (345489/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (345489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 13, 19, 81, 18, 77, 17], ⟨267, true, (28091/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [49, 63, 25, 20, 10, 67, 66], ⟨457, true, (16213/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 73, 79, 6, 17, 5, 83], ⟨67, true, (54561/500000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (54561/500000)⟩, ⟨457, true, (16213/125000)⟩, ⟨267, true, (28091/200000)⟩, ⟨123, true, (345489/1000000)⟩, ⟨234, true, (345489/1000000)⟩, ⟨357, true, (85767/500000)⟩, ⟨37, true, (179879/1000000)⟩, ⟨236, true, (159489/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (54561/500000)⟩, ⟨457, true, (16213/125000)⟩, ⟨267, true, (28091/200000)⟩, ⟨123, true, (345489/1000000)⟩, ⟨234, true, (345489/1000000)⟩, ⟨357, true, (85767/500000)⟩, ⟨236, true, (159489/1000000)⟩, ⟨136, true, (978/3125)⟩, ⟨259, true, (316091/1000000)⟩, ⟨16, true, (324037/1000000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (24731/125000)⟩, ⟨157, true, (7487/62500)⟩, ⟨127, true, (7257/62500)⟩, ⟨359, true, (61907/250000)⟩, ⟨478, true, (72009/250000)⟩, ⟨156, true, (8509/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 17, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [25, 37, 43, 6, 3, 21], ⟨136, false, (116159/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [26, 38, 44, 7, 9, 15, 32], ⟨569, true, (9139/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [25, 14, 15, 43, 8, 36, 9], ⟨367, true, (63697/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 32, 5, 16, 11, 33, 1], ⟨579, true, (13027/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [21, 32, 44, 6, 52, 13, 49], ⟨17, true, (12221/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [27, 37, 39, 42, 54, 16, 15], ⟨26, true, (156783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [28, 38, 40, 43, 9, 50, 48], ⟨126, true, (191477/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 27, 14, 44, 11, 10], ⟨236, true, (160017/1000000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (160017/1000000)⟩, ⟨126, true, (191477/500000)⟩, ⟨26, true, (156783/1000000)⟩, ⟨17, true, (12221/100000)⟩, ⟨579, true, (13027/100000)⟩, ⟨367, true, (63697/500000)⟩, ⟨569, true, (9139/62500)⟩, ⟨136, false, (116159/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [27, 20, 41, 13, 57, 18, 56], ⟨27, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 38, 6, 42, 12, 2], ⟨127, true, (58321/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 39, 7, 43, 48, 30], ⟨147, true, (69437/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 40, 8, 44, 46, 27], ⟨157, true, (59927/500000)⟩⟩, ⟨.polynomial 16, [22, 39], ⟨24, true, (197881/1000000)⟩⟩, ⟨.polynomial 17, [4, 59, 54], ⟨25, true, (306543/1000000)⟩⟩, ⟨.polynomial 18, [9, 14, 43], ⟨16, true, (81083/250000)⟩⟩, ⟨.polynomial 19, [7, 58, 52], ⟨234, true, (346017/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (346017/1000000)⟩, ⟨16, true, (81083/250000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨24, true, (197881/1000000)⟩, ⟨157, true, (59927/500000)⟩, ⟨147, true, (69437/500000)⟩, ⟨127, true, (58321/500000)⟩, ⟨27, true, (120543/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [57, 56, 12], ⟨259, true, (31627/100000)⟩⟩, ⟨.polynomial 21, [50, 14, 46], ⟨136, true, (156697/500000)⟩⟩, ⟨.polynomial 23, [2, 0, 21, 55, 39], ⟨236, true, (160377/1000000)⟩⟩, ⟨.polynomial 25, [3, 14, 57, 10, 22, 66, 43], ⟨37, true, (45087/250000)⟩⟩, ⟨.polynomial 10, [4, 8, 58, 61, 23, 21, 44], ⟨357, true, (172077/1000000)⟩⟩, ⟨.polynomial 12, [2, 64, 58], ⟨234, true, (346377/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (346377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 12, 18, 70, 17, 66, 16], ⟨267, true, (5623/40000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (5623/40000)⟩, ⟨123, true, (346377/1000000)⟩, ⟨234, true, (346377/1000000)⟩, ⟨357, true, (172077/1000000)⟩, ⟨37, true, (45087/250000)⟩, ⟨236, true, (160377/1000000)⟩, ⟨136, true, (156697/500000)⟩, ⟨259, true, (31627/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 61, 67, 5, 15, 4, 71], ⟨67, true, (109189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [50, 62, 68, 6, 2, 46], ⟨136, false, (58067/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [51, 63, 69, 7, 9, 40, 57], ⟨569, true, (117/800)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [50, 15, 17, 68, 8, 61, 9], ⟨367, true, (127577/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [46, 57, 4, 18, 11, 58, 1], ⟨579, true, (130337/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [46, 57, 69, 5, 77, 14, 74], ⟨17, true, (122247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [52, 62, 64, 67, 79, 17, 16], ⟨26, true, (156791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [53, 63, 65, 68, 8, 75, 73], ⟨126, true, (95783/250000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (95783/250000)⟩, ⟨26, true, (156791/1000000)⟩, ⟨17, true, (122247/1000000)⟩, ⟨579, true, (130337/1000000)⟩, ⟨367, true, (127577/1000000)⟩, ⟨569, true, (117/800)⟩, ⟨136, false, (58067/100000)⟩, ⟨67, true, (109189/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨126, true, (95783/250000)⟩, ⟨26, true, (156791/1000000)⟩, ⟨17, true, (122247/1000000)⟩, ⟨579, true, (130337/1000000)⟩, ⟨367, true, (127577/1000000)⟩, ⟨136, false, (58067/100000)⟩, ⟨67, true, (109189/1000000)⟩, ⟨123, true, (346377/1000000)⟩, ⟨234, true, (346377/1000000)⟩, ⟨357, true, (172077/1000000)⟩, ⟨136, true, (156697/500000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨157, true, (59927/500000)⟩, ⟨359, true, (61907/250000)⟩, ⟨478, true, (72009/250000)⟩, ⟨156, true, (8509/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 14, 18, 20, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [20, 19, 10, 36, 8, 7], ⟨236, true, (803/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 13, 33, 10, 49, 12, 48], ⟨27, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 30, 6, 34, 9, 2], ⟨127, true, (58419/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 31, 7, 35, 40, 22], ⟨147, true, (17363/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 32, 8, 36, 38, 19], ⟨157, true, (2997/25000)⟩⟩, ⟨.polynomial 16, [16, 31], ⟨24, true, (98943/500000)⟩⟩, ⟨.polynomial 17, [4, 51, 46], ⟨25, true, (19159/62500)⟩⟩, ⟨.polynomial 18, [9, 13, 35], ⟨16, true, (81109/250000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (81109/250000)⟩, ⟨25, true, (19159/62500)⟩, ⟨24, true, (98943/500000)⟩, ⟨157, true, (2997/25000)⟩, ⟨147, true, (17363/125000)⟩, ⟨127, true, (58419/500000)⟩, ⟨27, true, (3767/31250)⟩, ⟨236, true, (803/5000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [7, 50, 44], ⟨234, true, (1733/5000)⟩⟩, ⟨.polynomial 20, [49, 48, 12], ⟨259, true, (316337/1000000)⟩⟩, ⟨.polynomial 21, [42, 14, 38], ⟨136, true, (313577/1000000)⟩⟩, ⟨.polynomial 23, [2, 0, 18, 47, 31], ⟨236, true, (10047/62500)⟩⟩, ⟨.polynomial 25, [3, 14, 49, 10, 19, 58, 35], ⟨37, true, (180539/1000000)⟩⟩, ⟨.polynomial 12, [1, 55, 49], ⟨234, true, (5418/15625)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (5418/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [40, 11, 17, 61, 16, 57, 15], ⟨267, true, (140601/1000000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (140601/1000000)⟩, ⟨123, true, (5418/15625)⟩, ⟨234, true, (5418/15625)⟩, ⟨37, true, (180539/1000000)⟩, ⟨236, true, (10047/62500)⟩, ⟨136, true, (313577/1000000)⟩, ⟨259, true, (316337/1000000)⟩, ⟨234, true, (1733/5000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 52, 58, 4, 14, 3, 62], ⟨67, true, (3413/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [41, 53, 59, 5, 2, 37], ⟨136, false, (580617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [42, 54, 60, 6, 8, 31, 48], ⟨569, true, (146259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [41, 14, 16, 59, 7, 52, 8], ⟨367, true, (63827/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [37, 48, 4, 17, 10, 49, 1], ⟨579, true, (130361/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [37, 48, 60, 5, 68, 13, 65], ⟨17, true, (6113/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [43, 53, 55, 58, 70, 16, 15], ⟨26, true, (19599/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [44, 54, 56, 59, 8, 66, 64], ⟨126, true, (383207/1000000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (383207/1000000)⟩, ⟨26, true, (19599/125000)⟩, ⟨17, true, (6113/50000)⟩, ⟨579, true, (130361/1000000)⟩, ⟨367, true, (63827/500000)⟩, ⟨569, true, (146259/1000000)⟩, ⟨136, false, (580617/1000000)⟩, ⟨67, true, (3413/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨126, true, (383207/1000000)⟩, ⟨26, true, (19599/125000)⟩, ⟨17, true, (6113/50000)⟩, ⟨579, true, (130361/1000000)⟩, ⟨367, true, (63827/500000)⟩, ⟨136, false, (580617/1000000)⟩, ⟨67, true, (3413/31250)⟩, ⟨123, true, (5418/15625)⟩, ⟨234, true, (5418/15625)⟩, ⟨136, true, (313577/1000000)⟩, ⟨359, true, (61907/250000)⟩, ⟨478, true, (72009/250000)⟩, ⟨156, true, (8509/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [16, 15, 9, 30, 8, 7], ⟨236, true, (80423/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 23, 5, 27, 8, 1], ⟨127, true, (2923/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 24, 6, 28, 33, 17], ⟨147, true, (138917/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 25, 7, 29, 31, 15], ⟨157, true, (119891/1000000)⟩⟩, ⟨.polynomial 18, [6, 10, 26], ⟨16, true, (81119/250000)⟩⟩, ⟨.polynomial 19, [4, 41, 35], ⟨234, true, (173423/500000)⟩⟩, ⟨.polynomial 20, [40, 39, 9], ⟨259, true, (316361/1000000)⟩⟩, ⟨.polynomial 21, [33, 11, 29], ⟨136, true, (156827/500000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (156827/500000)⟩, ⟨259, true, (316361/1000000)⟩, ⟨234, true, (173423/500000)⟩, ⟨16, true, (81119/250000)⟩, ⟨157, true, (119891/1000000)⟩, ⟨147, true, (138917/1000000)⟩, ⟨127, true, (2923/25000)⟩, ⟨236, true, (80423/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [2, 0, 15, 38, 24], ⟨236, true, (160911/1000000)⟩⟩, ⟨.polynomial 12, [0, 45, 39], ⟨234, true, (346911/1000000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (346911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [31, 8, 13, 50, 12, 47, 11], ⟨267, true, (140611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [31, 42, 48, 3, 1, 28], ⟨136, false, (116119/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [32, 43, 49, 4, 6, 23, 37], ⟨569, true, (73131/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [32, 10, 12, 48, 5, 41, 6], ⟨367, true, (63843/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [29, 37, 3, 13, 8, 38, 1], ⟨579, true, (130371/1000000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (130371/1000000)⟩, ⟨367, true, (63843/500000)⟩, ⟨569, true, (73131/500000)⟩, ⟨136, false, (116119/200000)⟩, ⟨267, true, (140611/1000000)⟩, ⟨123, true, (346911/1000000)⟩, ⟨234, true, (346911/1000000)⟩, ⟨236, true, (160911/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [29, 37, 49, 4, 56, 11, 54], ⟨17, true, (24453/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [34, 42, 44, 47, 6, 54, 52], ⟨126, true, (191619/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [34, 33, 10, 48, 8, 7], ⟨236, true, (160951/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 41, 4, 45, 8, 1], ⟨127, true, (23391/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 42, 5, 46, 51, 35], ⟨147, true, (69461/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 43, 6, 47, 49, 33], ⟨157, true, (23979/200000)⟩⟩, ⟨.polynomial 19, [3, 58, 52], ⟨234, true, (346951/1000000)⟩⟩, ⟨.polynomial 20, [57, 56, 7], ⟨259, true, (316371/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (316371/1000000)⟩, ⟨234, true, (346951/1000000)⟩, ⟨157, true, (23979/200000)⟩, ⟨147, true, (69461/500000)⟩, ⟨127, true, (23391/200000)⟩, ⟨236, true, (160951/1000000)⟩, ⟨126, true, (191619/500000)⟩, ⟨17, true, (24453/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [50, 9, 46], ⟨136, true, (156843/500000)⟩⟩, ⟨.polynomial 23, [2, 0, 14, 55, 41], ⟨236, true, (80489/500000)⟩⟩, ⟨.polynomial 12, [0, 62, 56], ⟨234, true, (173489/500000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (173489/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 7, 11, 67, 29, 64, 10], ⟨267, true, (28123/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 59, 65, 3, 1, 45], ⟨136, false, (290293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [49, 60, 66, 4, 6, 40, 54], ⟨569, true, (18283/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 9, 11, 65, 5, 58, 6], ⟨367, true, (1277/10000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (1277/10000)⟩, ⟨569, true, (18283/125000)⟩, ⟨136, false, (290293/500000)⟩, ⟨267, true, (28123/200000)⟩, ⟨123, true, (173489/500000)⟩, ⟨234, true, (173489/500000)⟩, ⟨236, true, (80489/500000)⟩, ⟨136, true, (156843/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨367, true, (1277/10000)⟩, ⟨569, true, (18283/125000)⟩, ⟨136, false, (290293/500000)⟩, ⟨267, true, (28123/200000)⟩, ⟨123, true, (173489/500000)⟩, ⟨234, true, (173489/500000)⟩, ⟨136, true, (156843/500000)⟩, ⟨259, true, (316371/1000000)⟩, ⟨127, true, (23391/200000)⟩, ⟨478, true, (72009/250000)⟩, ⟨156, true, (8509/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86442694347091/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 12, 43, 44, 46, 47, 48, 49, 50, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [11, 16, 3, 8, 7, 17, 1], ⟨579, true, (1043/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [15, 19, 21, 24, 5, 31, 29], ⟨126, true, (95813/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [15, 14, 8, 25, 7, 6], ⟨236, true, (80497/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 19, 3, 22, 7, 1], ⟨127, true, (11697/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [6, 20, 4, 23, 25, 14], ⟨157, true, (119897/1000000)⟩⟩, ⟨.polynomial 19, [2, 34, 28], ⟨234, true, (173497/500000)⟩⟩, ⟨.polynomial 20, [33, 32, 5], ⟨259, true, (2531/8000)⟩⟩, ⟨.polynomial 21, [26, 7, 23], ⟨136, true, (3137/10000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (3137/10000)⟩, ⟨259, true, (2531/8000)⟩, ⟨234, true, (173497/500000)⟩, ⟨157, true, (119897/1000000)⟩, ⟨127, true, (11697/100000)⟩, ⟨236, true, (80497/500000)⟩, ⟨126, true, (95813/250000)⟩, ⟨579, true, (1043/8000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [2, 0, 12, 31, 21], ⟨236, true, (80503/500000)⟩⟩, ⟨.polynomial 12, [0, 38, 32], ⟨234, true, (173503/500000)⟩⟩, ⟨.polynomial 13, [0], ⟨123, true, (173503/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [26, 6, 7, 38, 1, 36, 35], ⟨347, true, (335573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [25, 24, 4, 35, 2, 1], ⟨236, true, (161013/1000000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (161013/1000000)⟩, ⟨347, true, (335573/1000000)⟩, ⟨123, true, (173503/500000)⟩, ⟨234, true, (173503/500000)⟩, ⟨236, true, (80503/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-2531/8000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-161013/1000000),[])]
def factor5 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-72009/250000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-335573/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨259, true, (2531/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((2531/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (161013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((161013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (72009/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((72009/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (335573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((335573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((628943/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((707437/1000000),1), ((31/251),(101773/200000)), ((31/251),(14003/25000)), ((707437/1000000),1)]

def box0 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535879/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((628621/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((152893/500000),(713673/1000000)), ((22103/31250),1), ((31/251),(101773/200000)), ((31/251),(14003/25000)), ((22103/31250),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(14003/25000)⟩, ⟨1,10,true,(22103/31250)⟩, ⟨2,3,true,(535879/1000000)⟩, ⟨3,13,true,(22103/31250)⟩, ⟨4,7,true,(26729/125000)⟩, ⟨5,11,false,(101773/200000)⟩, ⟨6,8,false,(594199/1000000)⟩, ⟨7,9,true,(152893/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535879/1000000),(220/251)), ((535943/1000000),(220/251)), ((535879/1000000),(220/251)), ((535879/1000000),(220/251)), ((628779/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((353691/500000),1), ((31/251),(101773/200000)), ((31/251),(14003/25000)), ((353691/500000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(628779/1000000)⟩, ⟨9,5,true,(535879/1000000)⟩, ⟨10,4,true,(535879/1000000)⟩, ⟨11,2,true,(535879/1000000)⟩, ⟨1,10,true,(353691/500000)⟩, ⟨2,3,true,(535943/1000000)⟩, ⟨3,13,true,(353691/500000)⟩, ⟨7,9,true,(1529/5000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(15821/31250)), ((31/251),(470329/1000000)), ((535943/1000000),(220/251)), ((535983/1000000),(220/251)), ((535943/1000000),(220/251)), ((535943/1000000),(220/251)), ((628943/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((707437/1000000),1), ((31/251),(101773/200000)), ((31/251),(14003/25000)), ((707437/1000000),1)]
def cutGroup2 : List Cut := [⟨8,6,true,(628879/1000000)⟩, ⟨9,5,true,(535943/1000000)⟩, ⟨10,4,true,(535943/1000000)⟩, ⟨11,2,true,(535943/1000000)⟩, ⟨1,10,true,(707437/1000000)⟩, ⟨2,3,true,(535983/1000000)⟩, ⟨3,13,true,(707437/1000000)⟩, ⟨8,6,true,(628943/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨9,5,true,(535983/1000000)⟩, ⟨10,4,true,(535983/1000000)⟩, ⟨11,2,true,(535983/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  exact coordinate_bounds p hbox hs hstate29


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmppm
