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

/-! The scalar contradiction of the RE/HA route BoundsRmmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmmmm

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

def facts : List SFact := [Bracket.fact (5,7,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb12 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,9) true) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨458, false, (9702409/25100000)⟩, ⟨145, false, (232507/500000)⟩, ⟨136, false, (5083733618019269/7875125000000000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,9) true (26011502391/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011502391/31500500000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41186462732701/62750000000000))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8354738617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8354738617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (-1,[157, 24]), (1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(-1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (1,[17, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 4 2 6 7 8
def clause : Clause := [[(-1,[267, 348]), (-1,[678, 234]), (-1,[278, 346]), (1,[268, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(-1,[257, 139]), (-1,[579, 123]), (1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 35, 31], ⟨456, false, (279297/1000000)⟩⟩, ⟨.polynomial 1, [60, 32, 59, 36, 6], ⟨36, true, (175457/1000000)⟩⟩, ⟨.polynomial 2, [68, 22, 57, 46, 14], ⟨247, true, (1981/20000)⟩⟩, ⟨.polynomial 3, [49, 38, 48, 39, 13], ⟨146, true, (86589/500000)⟩⟩, ⟨.polynomial 4, [51, 23, 47, 27, 5], ⟨259, true, (31131/250000)⟩⟩, ⟨.polynomial 5, [42, 24, 37, 28, 6], ⟨359, true, (32547/200000)⟩⟩, ⟨.polynomial 6, [42, 24, 36, 2, 8], ⟨147, true, (124929/1000000)⟩⟩, ⟨.polynomial 7, [52, 38, 49, 42, 6], ⟨236, true, (30967/250000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (30967/250000)⟩, ⟨147, true, (124929/1000000)⟩, ⟨359, true, (32547/200000)⟩, ⟨259, true, (31131/250000)⟩, ⟨146, true, (86589/500000)⟩, ⟨247, true, (1981/20000)⟩, ⟨36, true, (175457/1000000)⟩, ⟨456, false, (279297/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 49, 42, 73, 63, 57, 15], ⟨37, true, (10143/62500)⟩⟩, ⟨.polynomial 9, [65, 50, 2, 74, 64, 52, 16], ⟨17, true, (121403/1000000)⟩⟩, ⟨.polynomial 10, [77, 35, 68, 55, 75, 45, 19], ⟨46, true, (49513/500000)⟩⟩, ⟨.polynomial 11, [48, 29, 37, 39, 43, 33, 15], ⟨567, true, (49721/500000)⟩⟩, ⟨.polynomial 12, [10, 1, 47], ⟨34, true, (367483/1000000)⟩⟩, ⟨.polynomial 13, [4, 63, 40], ⟨39, true, (5442/15625)⟩⟩, ⟨.polynomial 14, [69, 4, 7], ⟨14, true, (84833/250000)⟩⟩, ⟨.polynomial 15, [4, 66, 36], ⟨48, true, (142513/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (142513/500000)⟩, ⟨14, true, (84833/250000)⟩, ⟨39, true, (5442/15625)⟩, ⟨34, true, (367483/1000000)⟩, ⟨567, true, (49721/500000)⟩, ⟨46, true, (49513/500000)⟩, ⟨17, true, (121403/1000000)⟩, ⟨37, true, (10143/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 61, 51], ⟨234, true, (77467/250000)⟩⟩, ⟨.polynomial 17, [14, 58, 41], ⟨245, true, (5701/20000)⟩⟩, ⟨.polynomial 18, [59, 57, 6], ⟨256, true, (142721/500000)⟩⟩, ⟨.polynomial 19, [19], ⟨258, true, (357449/1000000)⟩⟩, ⟨.polynomial 20, [5, 34], ⟨15, true, (7601/62500)⟩⟩, ⟨.polynomial 21, [55, 26], ⟨357, true, (1521/10000)⟩⟩, ⟨.polynomial 22, [42, 22], ⟨578, true, (173577/1000000)⟩⟩, ⟨.polynomial 23, [6], ⟨123, true, (77467/250000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (77467/250000)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨15, true, (7601/62500)⟩, ⟨258, true, (357449/1000000)⟩, ⟨256, true, (142721/500000)⟩, ⟨245, true, (5701/20000)⟩, ⟨234, true, (77467/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 25, [62], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [41, 53, 76, 17, 83, 63, 49], ⟨457, true, (67109/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [41, 0, 81, 82, 90, 72, 8], ⟨267, true, (120267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [42, 1, 82, 83, 89, 72, 8], ⟨278, true, (19603/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [42, 22, 19, 84, 96, 12, 5], ⟨237, true, (619/4000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 65, 75, 22, 92, 21, 85], ⟨67, true, (102763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [41, 66, 76, 23, 7, 35], ⟨136, false, (117163/200000)⟩⟩]
def state3 : List Endpoint := [⟨136, false, (117163/200000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨237, true, (619/4000)⟩, ⟨278, true, (19603/125000)⟩, ⟨267, true, (120267/1000000)⟩, ⟨457, true, (67109/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [42, 67, 77, 24, 27, 26, 55], ⟨569, true, (26817/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [42, 11, 74, 3, 98, 91], ⟨57, true, (50611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [43, 12, 75, 4, 94, 20, 87], ⟨79, true, (12453/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [44, 13, 76, 5, 78, 67], ⟨157, true, (67727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [45, 14, 77, 6, 76, 65, 55], ⟨179, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [45, 64, 75, 7, 19, 74, 60], ⟨457, true, (34923/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [46, 65, 76, 8, 19, 69, 5], ⟨567, true, (1197/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [46, 1, 80, 36, 103, 24, 18], ⟨17, true, (132221/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (132221/1000000)⟩, ⟨567, true, (1197/10000)⟩, ⟨457, true, (34923/250000)⟩, ⟨179, true, (28993/250000)⟩, ⟨157, true, (67727/500000)⟩, ⟨79, true, (12453/100000)⟩, ⟨57, true, (50611/500000)⟩, ⟨569, true, (26817/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (132221/1000000)⟩, ⟨567, true, (1197/10000)⟩, ⟨457, true, (34923/250000)⟩, ⟨179, true, (28993/250000)⟩, ⟨157, true, (67727/500000)⟩, ⟨79, true, (12453/100000)⟩, ⟨57, true, (50611/500000)⟩, ⟨569, true, (26817/250000)⟩, ⟨136, false, (117163/200000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨237, true, (619/4000)⟩, ⟨278, true, (19603/125000)⟩, ⟨267, true, (120267/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨15, true, (7601/62500)⟩, ⟨234, true, (77467/250000)⟩, ⟨48, true, (142513/500000)⟩, ⟨34, true, (367483/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨37, true, (10143/62500)⟩, ⟨359, true, (32547/200000)⟩, ⟨146, true, (86589/500000)⟩, ⟨247, true, (1981/20000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 23, 24, 27, 29, 31, 34, 36, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 83, 85, 88, 92, 95, 98, 100, 101, 104, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [32, 2, 60, 25, 35, 30], ⟨347, false, (107419/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [33, 3, 61, 26, 32, 28], ⟨478, false, (525211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [32, 49, 54, 58, 74, 73, 72], ⟨26, true, (125509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [33, 50, 55, 59, 23, 69], ⟨36, true, (11267/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [34, 51, 56, 60, 38, 36], ⟨256, false, (583173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 9, 56, 21, 77, 75, 74], ⟨27, true, (10349/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 47, 56, 57, 63, 30], ⟨147, true, (137667/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 48, 57, 58, 30, 49, 14], ⟨579, true, (21267/200000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (21267/200000)⟩, ⟨147, true, (137667/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨36, true, (11267/62500)⟩, ⟨26, true, (125509/1000000)⟩, ⟨478, false, (525211/1000000)⟩, ⟨347, false, (107419/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [6, 48, 52, 53, 26, 18, 71], ⟨236, true, (28467/200000)⟩⟩, ⟨.polynomial 26, [5, 30, 65], ⟨34, true, (186149/500000)⟩⟩, ⟨.polynomial 27, [32, 15, 59], ⟨39, true, (189909/500000)⟩⟩, ⟨.polynomial 28, [76, 17, 13], ⟨45, true, (166957/500000)⟩⟩, ⟨.polynomial 29, [77, 12, 5], ⟨14, true, (45361/125000)⟩⟩, ⟨.polynomial 30, [13, 22, 54], ⟨16, true, (20499/62500)⟩⟩, ⟨.polynomial 31, [5, 76, 70], ⟨234, true, (65667/200000)⟩⟩, ⟨.polynomial 32, [25, 75, 31], ⟨235, true, (7997/20000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (7997/20000)⟩, ⟨234, true, (65667/200000)⟩, ⟨16, true, (20499/62500)⟩, ⟨14, true, (45361/125000)⟩, ⟨45, true, (166957/500000)⟩, ⟨39, true, (189909/500000)⟩, ⟨34, true, (186149/500000)⟩, ⟨236, true, (28467/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [41, 76, 18], ⟨245, true, (165871/500000)⟩⟩, ⟨.polynomial 34, [77, 29, 18], ⟨256, true, (332967/1000000)⟩⟩, ⟨.polynomial 35, [78, 29, 33], ⟨258, true, (423401/1000000)⟩⟩, ⟨.polynomial 36, [70, 68, 22], ⟨139, true, (75493/250000)⟩⟩, ⟨.polynomial 1, [10, 72, 86, 76, 50], ⟨36, true, (90617/500000)⟩⟩, ⟨.polynomial 37, [6, 73, 5, 77, 51], ⟨236, true, (18193/125000)⟩⟩, ⟨.polynomial 38, [10, 64, 39, 68, 36], ⟨59, true, (27689/200000)⟩⟩, ⟨.polynomial 4, [6, 65, 84, 69, 37], ⟨259, true, (205263/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (205263/1000000)⟩, ⟨59, true, (27689/200000)⟩, ⟨236, true, (18193/125000)⟩, ⟨36, true, (90617/500000)⟩, ⟨139, true, (75493/250000)⟩, ⟨258, true, (423401/1000000)⟩, ⟨256, true, (332967/1000000)⟩, ⟨245, true, (165871/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [82, 66, 77, 70, 38], ⟨359, true, (247301/1000000)⟩⟩, ⟨.polynomial 39, [82, 67, 5, 73, 38], ⟨149, true, (35311/250000)⟩⟩, ⟨.polynomial 40, [87, 91, 30, 97, 86, 13, 63], ⟨127, true, (27217/200000)⟩⟩, ⟨.polynomial 8, [17, 87, 82, 97, 92, 11, 59], ⟨37, true, (183507/1000000)⟩⟩, ⟨.polynomial 41, [93, 9, 71, 98, 47, 88, 60], ⟨78, true, (174479/1000000)⟩⟩, ⟨.polynomial 42, [15, 89, 70, 99, 38, 90, 24], ⟨17, true, (140659/1000000)⟩⟩, ⟨.polynomial 43, [72, 55, 4, 90, 76, 3, 44], ⟨279, true, (114389/1000000)⟩⟩, ⟨.polynomial 44, [40, 85, 71, 21, 2, 87, 30], ⟨68, true, (11247/100000)⟩⟩]
def state8 : List Endpoint := [⟨68, true, (11247/100000)⟩, ⟨279, true, (114389/1000000)⟩, ⟨17, true, (140659/1000000)⟩, ⟨78, true, (174479/1000000)⟩, ⟨37, true, (183507/1000000)⟩, ⟨127, true, (27217/200000)⟩, ⟨149, true, (35311/250000)⟩, ⟨359, true, (247301/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [44, 86, 72, 17, 43, 88, 31], ⟨268, true, (104831/1000000)⟩⟩, ⟨.polynomial 46, [103, 82, 93, 22, 27, 8, 66], ⟨57, true, (10243/100000)⟩⟩, ⟨.polynomial 47, [104, 77, 15, 99, 102, 36, 70], ⟨247, true, (115237/1000000)⟩⟩, ⟨.polynomial 48, [93, 38, 83, 84, 92, 27, 48], ⟨479, true, (4079/25000)⟩⟩, ⟨.polynomial 12, [15, 57, 92], ⟨34, true, (18663/50000)⟩⟩, ⟨.polynomial 49, [102, 3, 39], ⟨45, true, (167561/500000)⟩⟩, ⟨.polynomial 14, [103, 8, 31], ⟨14, true, (185663/500000)⟩⟩, ⟨.polynomial 15, [60, 7, 83], ⟨48, true, (19031/62500)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (19031/62500)⟩, ⟨14, true, (185663/500000)⟩, ⟨45, true, (167561/500000)⟩, ⟨34, true, (18663/50000)⟩, ⟨479, true, (4079/25000)⟩, ⟨247, true, (115237/1000000)⟩, ⟨57, true, (10243/100000)⟩, ⟨268, true, (104831/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨48, true, (19031/62500)⟩, ⟨14, true, (185663/500000)⟩, ⟨45, true, (167561/500000)⟩, ⟨34, true, (18663/50000)⟩, ⟨479, true, (4079/25000)⟩, ⟨247, true, (115237/1000000)⟩, ⟨57, true, (10243/100000)⟩, ⟨268, true, (104831/1000000)⟩, ⟨279, true, (114389/1000000)⟩, ⟨17, true, (140659/1000000)⟩, ⟨37, true, (183507/1000000)⟩, ⟨149, true, (35311/250000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨259, true, (205263/1000000)⟩, ⟨59, true, (27689/200000)⟩, ⟨236, true, (18193/125000)⟩, ⟨139, true, (75493/250000)⟩, ⟨258, true, (423401/1000000)⟩, ⟨256, true, (332967/1000000)⟩, ⟨235, true, (7997/20000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨457, true, (34923/250000)⟩, ⟨79, true, (12453/100000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 34, 35, 37, 42, 45, 49, 53, 54, 55, 56, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [69, 24, 4], ⟨49, true, (38069/100000)⟩⟩, ⟨.polynomial 51, [10, 26, 48], ⟨16, true, (168211/500000)⟩⟩, ⟨.polynomial 16, [17, 68, 62], ⟨234, true, (41443/125000)⟩⟩, ⟨.polynomial 17, [8, 67, 26], ⟨245, true, (347929/1000000)⟩⟩, ⟨.polynomial 52, [70, 11, 54], ⟨248, true, (290831/1000000)⟩⟩, ⟨.polynomial 20, [6, 48], ⟨15, true, (66541/500000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (41443/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 61, 31, 17, 9, 69, 59], ⟨457, true, (4607/31250)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (4607/31250)⟩, ⟨123, true, (41443/125000)⟩, ⟨15, true, (66541/500000)⟩, ⟨248, true, (290831/1000000)⟩, ⟨245, true, (347929/1000000)⟩, ⟨234, true, (41443/125000)⟩, ⟨16, true, (168211/500000)⟩, ⟨49, true, (38069/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [51, 0, 14, 77, 83, 5, 27], ⟨237, true, (21713/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [52, 1, 15, 78, 31, 75, 27], ⟨267, true, (67151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [53, 2, 16, 79, 82, 5, 27], ⟨278, true, (170687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 71, 77, 26, 31, 21, 80], ⟨67, true, (107231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 72, 78, 27, 5, 47], ⟨136, false, (14569/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [54, 73, 79, 28, 26, 25, 65], ⟨569, true, (130561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 43, 78, 5, 77, 30, 62], ⟨179, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [54, 69, 23, 6, 11, 77, 67], ⟨457, true, (152741/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (152741/1000000)⟩, ⟨179, true, (118809/1000000)⟩, ⟨569, true, (130561/1000000)⟩, ⟨136, false, (14569/25000)⟩, ⟨67, true, (107231/1000000)⟩, ⟨278, true, (170687/1000000)⟩, ⟨267, true, (67151/500000)⟩, ⟨237, true, (21713/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [55, 70, 24, 7, 34, 73, 2], ⟨567, true, (65651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [55, 1, 81, 22, 88, 16, 31], ⟨79, true, (141741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [56, 2, 82, 23, 59, 54], ⟨347, false, (532293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [57, 3, 83, 24, 56, 52], ⟨478, false, (129617/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [41, 3, 10, 84, 93, 14, 18], ⟨17, true, (141049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [57, 74, 78, 81, 24, 91], ⟨36, true, (90713/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 69, 77, 78, 34, 70, 8], ⟨579, true, (61809/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 69, 73, 74, 20, 14, 90], ⟨236, true, (18783/125000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (18783/125000)⟩, ⟨579, true, (61809/500000)⟩, ⟨36, true, (90713/500000)⟩, ⟨17, true, (141049/1000000)⟩, ⟨478, false, (129617/250000)⟩, ⟨347, false, (532293/1000000)⟩, ⟨79, true, (141741/1000000)⟩, ⟨567, true, (65651/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [2, 54, 84], ⟨34, true, (93363/250000)⟩⟩, ⟨.polynomial 27, [35, 7, 79], ⟨39, true, (52281/125000)⟩⟩, ⟨.polynomial 28, [95, 32, 10], ⟨45, true, (348171/1000000)⟩⟩, ⟨.polynomial 30, [6, 15, 74], ⟨16, true, (2133/6250)⟩⟩, ⟨.polynomial 31, [4, 94, 88], ⟨234, true, (42033/125000)⟩⟩, ⟨.polynomial 32, [20, 93, 58], ⟨235, true, (104701/250000)⟩⟩, ⟨.polynomial 33, [35, 94, 14], ⟨245, true, (180489/500000)⟩⟩, ⟨.polynomial 34, [95, 21, 14], ⟨256, true, (89651/250000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (89651/250000)⟩, ⟨245, true, (180489/500000)⟩, ⟨235, true, (104701/250000)⟩, ⟨234, true, (42033/125000)⟩, ⟨16, true, (2133/6250)⟩, ⟨45, true, (348171/1000000)⟩, ⟨39, true, (52281/125000)⟩, ⟨34, true, (93363/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (89651/250000)⟩, ⟨245, true, (180489/500000)⟩, ⟨235, true, (104701/250000)⟩, ⟨234, true, (42033/125000)⟩, ⟨16, true, (2133/6250)⟩, ⟨45, true, (348171/1000000)⟩, ⟨39, true, (52281/125000)⟩, ⟨34, true, (93363/250000)⟩, ⟨579, true, (61809/500000)⟩, ⟨347, false, (532293/1000000)⟩, ⟨79, true, (141741/1000000)⟩, ⟨457, true, (152741/1000000)⟩, ⟨179, true, (118809/1000000)⟩, ⟨67, true, (107231/1000000)⟩, ⟨278, true, (170687/1000000)⟩, ⟨267, true, (67151/500000)⟩, ⟨123, true, (41443/125000)⟩, ⟨15, true, (66541/500000)⟩, ⟨48, true, (19031/62500)⟩, ⟨149, true, (35311/250000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 16, 17, 20, 21, 22, 25, 26, 32, 43, 44, 52, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [61, 14, 26], ⟨258, true, (27329/62500)⟩⟩, ⟨.polynomial 36, [54, 52, 13], ⟨139, true, (304809/1000000)⟩⟩, ⟨.polynomial 1, [9, 56, 69, 59, 35], ⟨36, true, (36293/200000)⟩⟩, ⟨.polynomial 37, [6, 57, 5, 60, 36], ⟨236, true, (150917/1000000)⟩⟩, ⟨.polynomial 53, [63, 23, 62, 53, 36], ⟨145, true, (31471/250000)⟩⟩, ⟨.polynomial 38, [10, 50, 22, 54, 30], ⟨59, true, (146263/1000000)⟩⟩, ⟨.polynomial 4, [7, 51, 68, 55, 31], ⟨259, true, (214149/1000000)⟩⟩, ⟨.polynomial 39, [65, 52, 5, 2, 31], ⟨149, true, (28547/200000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (28547/200000)⟩, ⟨259, true, (214149/1000000)⟩, ⟨59, true, (146263/1000000)⟩, ⟨145, true, (31471/250000)⟩, ⟨236, true, (150917/1000000)⟩, ⟨36, true, (36293/200000)⟩, ⟨139, true, (304809/1000000)⟩, ⟨258, true, (27329/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [15, 69, 64, 79, 74, 10, 43], ⟨37, true, (46589/250000)⟩⟩, ⟨.polynomial 41, [75, 8, 55, 80, 27, 70, 44], ⟨78, true, (89601/500000)⟩⟩, ⟨.polynomial 42, [14, 71, 54, 81, 23, 72, 32], ⟨17, true, (36353/250000)⟩⟩, ⟨.polynomial 54, [40, 72, 55, 12, 59, 73, 33], ⟨147, true, (8749/62500)⟩⟩, ⟨.polynomial 44, [25, 67, 55, 19, 2, 69, 21], ⟨68, true, (28823/250000)⟩⟩, ⟨.polynomial 45, [28, 68, 56, 16, 27, 70, 22], ⟨268, true, (112037/1000000)⟩⟩, ⟨.polynomial 55, [75, 12, 22, 30, 7, 67, 38], ⟨279, true, (123783/1000000)⟩⟩, ⟨.polynomial 46, [86, 66, 76, 21, 36, 35, 51], ⟨57, true, (13397/125000)⟩⟩]
def state15 : List Endpoint := [⟨57, true, (13397/125000)⟩, ⟨279, true, (123783/1000000)⟩, ⟨268, true, (112037/1000000)⟩, ⟨68, true, (28823/250000)⟩, ⟨147, true, (8749/62500)⟩, ⟨17, true, (36353/250000)⟩, ⟨78, true, (89601/500000)⟩, ⟨37, true, (46589/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [87, 62, 15, 82, 85, 27, 55], ⟨247, true, (29523/250000)⟩⟩, ⟨.polynomial 48, [76, 29, 12, 68, 75, 25, 41], ⟨479, true, (453/2500)⟩⟩, ⟨.polynomial 12, [15, 46, 75], ⟨34, true, (373491/1000000)⟩⟩, ⟨.polynomial 49, [85, 3, 30], ⟨45, true, (352917/1000000)⟩⟩, ⟨.polynomial 14, [86, 9, 8], ⟨14, true, (94599/250000)⟩⟩, ⟨.polynomial 15, [49, 8, 68], ⟨48, true, (153659/500000)⟩⟩, ⟨.polynomial 50, [88, 32, 4], ⟨49, true, (415941/1000000)⟩⟩, ⟨.polynomial 16, [19, 86, 80], ⟨234, true, (336917/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (336917/1000000)⟩, ⟨49, true, (415941/1000000)⟩, ⟨48, true, (153659/500000)⟩, ⟨14, true, (94599/250000)⟩, ⟨45, true, (352917/1000000)⟩, ⟨34, true, (373491/1000000)⟩, ⟨479, true, (453/2500)⟩, ⟨247, true, (29523/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [7, 85, 35], ⟨245, true, (363833/1000000)⟩⟩, ⟨.polynomial 52, [88, 11, 72], ⟨248, true, (298037/1000000)⟩⟩, ⟨.polynomial 20, [5, 66], ⟨15, true, (2119/15625)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (336917/1000000)⟩⟩, ⟨.polynomial 24, [23], ⟨134, false, (218529/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [70, 80, 39, 20, 9, 88, 78], ⟨457, true, (15321/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [70, 0, 14, 96, 102, 6, 32], ⟨237, true, (11187/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [71, 1, 15, 97, 54, 94, 31], ⟨267, true, (69111/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (69111/500000)⟩, ⟨237, true, (11187/62500)⟩, ⟨457, true, (15321/100000)⟩, ⟨134, false, (218529/250000)⟩, ⟨123, true, (336917/1000000)⟩, ⟨15, true, (2119/15625)⟩, ⟨248, true, (298037/1000000)⟩, ⟨245, true, (363833/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 2, 16, 98, 101, 6, 31], ⟨278, true, (175259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 90, 96, 29, 54, 24, 99], ⟨67, true, (107633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [72, 91, 97, 30, 6, 5], ⟨136, false, (116059/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [73, 92, 98, 31, 28, 55, 84], ⟨569, true, (65907/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 63, 97, 5, 96, 34, 81], ⟨179, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [73, 88, 22, 6, 12, 96, 86], ⟨457, true, (78513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [74, 89, 23, 7, 38, 92, 2], ⟨567, true, (13503/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [74, 1, 100, 22, 107, 16, 33], ⟨79, true, (7417/50000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (7417/50000)⟩, ⟨567, true, (13503/100000)⟩, ⟨457, true, (78513/500000)⟩, ⟨179, true, (2979/25000)⟩, ⟨569, true, (65907/500000)⟩, ⟨136, false, (116059/200000)⟩, ⟨67, true, (107633/1000000)⟩, ⟨278, true, (175259/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨79, true, (7417/50000)⟩, ⟨567, true, (13503/100000)⟩, ⟨457, true, (78513/500000)⟩, ⟨179, true, (2979/25000)⟩, ⟨569, true, (65907/500000)⟩, ⟨136, false, (116059/200000)⟩, ⟨67, true, (107633/1000000)⟩, ⟨278, true, (175259/1000000)⟩, ⟨267, true, (69111/500000)⟩, ⟨237, true, (11187/62500)⟩, ⟨123, true, (336917/1000000)⟩, ⟨15, true, (2119/15625)⟩, ⟨234, true, (336917/1000000)⟩, ⟨48, true, (153659/500000)⟩, ⟨34, true, (373491/1000000)⟩, ⟨479, true, (453/2500)⟩, ⟨247, true, (29523/250000)⟩, ⟨57, true, (13397/125000)⟩, ⟨17, true, (36353/250000)⟩, ⟨37, true, (46589/250000)⟩, ⟨149, true, (28547/200000)⟩, ⟨579, true, (61809/500000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 18, 21, 22, 23, 24, 29, 31, 32, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [37, 2, 60, 16, 39, 35], ⟨347, false, (265723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [38, 3, 61, 17, 37, 34], ⟨478, false, (258639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [37, 52, 56, 59, 16, 68], ⟨36, true, (181473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [38, 53, 57, 60, 54, 18, 24], ⟨679, true, (29187/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 48, 56, 57, 26, 49, 8], ⟨579, true, (123949/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 48, 52, 53, 17, 14, 68], ⟨236, true, (152313/1000000)⟩⟩, ⟨.polynomial 26, [3, 36, 63], ⟨34, true, (373499/1000000)⟩⟩, ⟨.polynomial 27, [26, 7, 58], ⟨39, true, (26731/62500)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (26731/62500)⟩, ⟨34, true, (373499/1000000)⟩, ⟨236, true, (152313/1000000)⟩, ⟨579, true, (123949/1000000)⟩, ⟨679, true, (29187/250000)⟩, ⟨36, true, (181473/1000000)⟩, ⟨478, false, (258639/500000)⟩, ⟨347, false, (265723/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [73, 25, 10], ⟨45, true, (178601/500000)⟩⟩, ⟨.polynomial 30, [27, 15, 53], ⟨16, true, (69209/200000)⟩⟩, ⟨.polynomial 56, [16, 10, 6], ⟨69, true, (372721/1000000)⟩⟩, ⟨.polynomial 31, [5, 73, 68], ⟨234, true, (338313/1000000)⟩⟩, ⟨.polynomial 32, [21, 72, 41], ⟨235, true, (106023/250000)⟩⟩, ⟨.polynomial 33, [29, 73, 15], ⟨245, true, (184059/500000)⟩⟩, ⟨.polynomial 34, [74, 22, 15], ⟨256, true, (91563/250000)⟩⟩, ⟨.polynomial 35, [75, 22, 43], ⟨258, true, (110459/250000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (110459/250000)⟩, ⟨256, true, (91563/250000)⟩, ⟨245, true, (184059/500000)⟩, ⟨235, true, (106023/250000)⟩, ⟨234, true, (338313/1000000)⟩, ⟨69, true, (372721/1000000)⟩, ⟨16, true, (69209/200000)⟩, ⟨45, true, (178601/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [69, 67, 19], ⟨139, true, (7629/25000)⟩⟩, ⟨.polynomial 1, [10, 71, 83, 74, 52], ⟨36, true, (90737/500000)⟩⟩, ⟨.polynomial 53, [77, 38, 76, 67, 52], ⟨145, true, (31597/250000)⟩⟩, ⟨.polynomial 38, [10, 64, 30, 68, 46], ⟨59, true, (74889/500000)⟩⟩, ⟨.polynomial 4, [6, 65, 81, 69, 47], ⟨259, true, (216319/1000000)⟩⟩, ⟨.polynomial 39, [79, 66, 4, 2, 47], ⟨149, true, (14301/100000)⟩⟩, ⟨.polynomial 7, [84, 76, 7, 79, 54], ⟨236, true, (152921/1000000)⟩⟩, ⟨.polynomial 8, [16, 83, 79, 93, 88, 10, 60], ⟨37, true, (23389/125000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (23389/125000)⟩, ⟨236, true, (152921/1000000)⟩, ⟨149, true, (14301/100000)⟩, ⟨259, true, (216319/1000000)⟩, ⟨59, true, (74889/500000)⟩, ⟨145, true, (31597/250000)⟩, ⟨36, true, (90737/500000)⟩, ⟨139, true, (7629/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [89, 8, 70, 94, 37, 84, 61], ⟨78, true, (180249/1000000)⟩⟩, ⟨.polynomial 42, [15, 85, 69, 95, 31, 86, 49], ⟨17, true, (18301/125000)⟩⟩, ⟨.polynomial 54, [57, 86, 70, 12, 74, 87, 50], ⟨147, true, (141123/1000000)⟩⟩, ⟨.polynomial 44, [33, 82, 70, 20, 2, 84, 26], ⟨68, true, (115737/1000000)⟩⟩, ⟨.polynomial 45, [36, 83, 71, 16, 35, 85, 27], ⟨268, true, (5703/50000)⟩⟩, ⟨.polynomial 55, [89, 12, 24, 39, 8, 82, 55], ⟨279, true, (1956/15625)⟩⟩, ⟨.polynomial 46, [100, 81, 90, 22, 53, 52, 68], ⟨57, true, (108343/1000000)⟩⟩, ⟨.polynomial 47, [101, 77, 15, 96, 99, 33, 71], ⟨247, true, (14879/125000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (14879/125000)⟩, ⟨57, true, (108343/1000000)⟩, ⟨279, true, (1956/15625)⟩, ⟨268, true, (5703/50000)⟩, ⟨68, true, (115737/1000000)⟩, ⟨147, true, (141123/1000000)⟩, ⟨17, true, (18301/125000)⟩, ⟨78, true, (180249/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (14879/125000)⟩, ⟨57, true, (108343/1000000)⟩, ⟨279, true, (1956/15625)⟩, ⟨268, true, (5703/50000)⟩, ⟨68, true, (115737/1000000)⟩, ⟨147, true, (141123/1000000)⟩, ⟨17, true, (18301/125000)⟩, ⟨37, true, (23389/125000)⟩, ⟨236, true, (152921/1000000)⟩, ⟨149, true, (14301/100000)⟩, ⟨259, true, (216319/1000000)⟩, ⟨59, true, (74889/500000)⟩, ⟨145, true, (31597/250000)⟩, ⟨36, true, (90737/500000)⟩, ⟨139, true, (7629/25000)⟩, ⟨258, true, (110459/250000)⟩, ⟨256, true, (91563/250000)⟩, ⟨235, true, (106023/250000)⟩, ⟨69, true, (372721/1000000)⟩, ⟨579, true, (123949/1000000)⟩, ⟨457, true, (78513/500000)⟩, ⟨179, true, (2979/25000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 27, 34, 35, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [59, 21, 12, 51, 58, 19, 26], ⟨479, true, (4543/25000)⟩⟩, ⟨.polynomial 12, [14, 31, 58], ⟨34, true, (747/2000)⟩⟩, ⟨.polynomial 14, [67, 8, 7], ⟨14, true, (380531/1000000)⟩⟩, ⟨.polynomial 15, [33, 7, 50], ⟨48, true, (307763/1000000)⟩⟩, ⟨.polynomial 16, [12, 66, 61], ⟨234, true, (338921/1000000)⟩⟩, ⟨.polynomial 17, [5, 65, 25], ⟨245, true, (184529/500000)⟩⟩, ⟨.polynomial 52, [68, 9, 53], ⟨248, true, (15003/50000)⟩⟩, ⟨.polynomial 20, [4, 48], ⟨15, true, (136381/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (136381/1000000)⟩, ⟨248, true, (15003/50000)⟩, ⟨245, true, (184529/500000)⟩, ⟨234, true, (338921/1000000)⟩, ⟨48, true, (307763/1000000)⟩, ⟨14, true, (380531/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨479, true, (4543/25000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [3], ⟨123, true, (338921/1000000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (218403/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 39, 11, 17, 74, 24, 55], ⟨179, true, (14903/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [52, 31, 12, 76, 81, 6, 28], ⟨237, true, (90253/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [53, 32, 13, 77, 37, 74, 28], ⟨267, true, (69747/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [54, 33, 14, 78, 80, 6, 28], ⟨278, true, (35321/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 71, 76, 22, 37, 21, 79], ⟨67, true, (107739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [54, 72, 77, 23, 6, 5], ⟨136, false, (579651/1000000)⟩⟩]
def state24 : List Endpoint := [⟨136, false, (579651/1000000)⟩, ⟨67, true, (107739/1000000)⟩, ⟨278, true, (35321/200000)⟩, ⟨267, true, (69747/500000)⟩, ⟨237, true, (90253/500000)⟩, ⟨179, true, (14903/125000)⟩, ⟨134, false, (218403/250000)⟩, ⟨123, true, (338921/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 73, 78, 24, 26, 38, 65], ⟨569, true, (132119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [55, 68, 19, 5, 11, 76, 66], ⟨457, true, (158017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [56, 69, 20, 6, 34, 72, 1], ⟨567, true, (68063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [56, 1, 79, 19, 58, 54], ⟨347, false, (531167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [57, 2, 80, 20, 56, 53], ⟨478, false, (516887/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [45, 2, 8, 81, 87, 32, 39], ⟨79, true, (37797/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [57, 72, 76, 79, 73, 21, 41], ⟨679, true, (58459/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [7, 67, 75, 76, 45, 68, 6], ⟨579, true, (1938/15625)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (1938/15625)⟩, ⟨679, true, (58459/500000)⟩, ⟨79, true, (37797/250000)⟩, ⟨478, false, (516887/1000000)⟩, ⟨347, false, (531167/1000000)⟩, ⟨567, true, (68063/500000)⟩, ⟨457, true, (158017/1000000)⟩, ⟨569, true, (132119/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 67, 71, 72, 19, 12, 87], ⟨236, true, (152991/1000000)⟩⟩, ⟨.polynomial 27, [32, 3, 76], ⟨39, true, (4313/10000)⟩⟩, ⟨.polynomial 28, [91, 27, 8], ⟨45, true, (1123/3125)⟩⟩, ⟨.polynomial 30, [33, 12, 71], ⟨16, true, (347147/1000000)⟩⟩, ⟨.polynomial 56, [13, 6, 5], ⟨69, true, (75169/200000)⟩⟩, ⟨.polynomial 31, [4, 91, 86], ⟨234, true, (338991/1000000)⟩⟩, ⟨.polynomial 32, [18, 90, 59], ⟨235, true, (212803/500000)⟩⟩, ⟨.polynomial 33, [31, 91, 13], ⟨245, true, (370049/1000000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (370049/1000000)⟩, ⟨235, true, (212803/500000)⟩, ⟨234, true, (338991/1000000)⟩, ⟨69, true, (75169/200000)⟩, ⟨16, true, (347147/1000000)⟩, ⟨45, true, (1123/3125)⟩, ⟨39, true, (4313/10000)⟩, ⟨236, true, (152991/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨245, true, (370049/1000000)⟩, ⟨235, true, (212803/500000)⟩, ⟨234, true, (338991/1000000)⟩, ⟨69, true, (75169/200000)⟩, ⟨16, true, (347147/1000000)⟩, ⟨45, true, (1123/3125)⟩, ⟨39, true, (4313/10000)⟩, ⟨579, true, (1938/15625)⟩, ⟨347, false, (531167/1000000)⟩, ⟨567, true, (68063/500000)⟩, ⟨457, true, (158017/1000000)⟩, ⟨67, true, (107739/1000000)⟩, ⟨278, true, (35321/200000)⟩, ⟨267, true, (69747/500000)⟩, ⟨179, true, (14903/125000)⟩, ⟨123, true, (338921/1000000)⟩, ⟨15, true, (136381/1000000)⟩, ⟨48, true, (307763/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨149, true, (14301/100000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 17, 18, 19, 21, 23, 24, 28, 30, 41, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [56, 13, 9], ⟨256, true, (18431/50000)⟩⟩, ⟨.polynomial 35, [57, 13, 27], ⟨258, true, (221591/500000)⟩⟩, ⟨.polynomial 36, [51, 49, 16], ⟨139, true, (38153/125000)⟩⟩, ⟨.polynomial 53, [58, 22, 57, 48, 34], ⟨145, true, (126481/1000000)⟩⟩, ⟨.polynomial 38, [9, 45, 20, 49, 29], ⟨59, true, (75333/500000)⟩⟩, ⟨.polynomial 4, [5, 46, 62, 50, 30], ⟨259, true, (108453/500000)⟩⟩, ⟨.polynomial 39, [60, 47, 3, 2, 30], ⟨149, true, (143061/1000000)⟩⟩, ⟨.polynomial 7, [65, 57, 6, 60, 37], ⟨236, true, (153709/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (153709/1000000)⟩, ⟨149, true, (143061/1000000)⟩, ⟨259, true, (108453/500000)⟩, ⟨59, true, (75333/500000)⟩, ⟨145, true, (126481/1000000)⟩, ⟨139, true, (38153/125000)⟩, ⟨258, true, (221591/500000)⟩, ⟨256, true, (18431/50000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [26, 64, 60, 73, 69, 9, 41], ⟨37, true, (187327/1000000)⟩⟩, ⟨.polynomial 41, [70, 7, 51, 74, 26, 65, 42], ⟨78, true, (180503/1000000)⟩⟩, ⟨.polynomial 42, [14, 66, 50, 75, 21, 67, 32], ⟨17, true, (146647/1000000)⟩⟩, ⟨.polynomial 54, [40, 67, 51, 11, 55, 68, 33], ⟨147, true, (141431/1000000)⟩⟩, ⟨.polynomial 44, [23, 63, 51, 30, 2, 65, 20], ⟨68, true, (115861/1000000)⟩⟩, ⟨.polynomial 45, [26, 64, 52, 15, 25, 66, 21], ⟨268, true, (114697/1000000)⟩⟩, ⟨.polynomial 55, [70, 11, 21, 29, 8, 63, 38], ⟨279, true, (31413/250000)⟩⟩, ⟨.polynomial 46, [80, 62, 71, 21, 36, 35, 49], ⟨57, true, (27197/250000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (27197/250000)⟩, ⟨279, true, (31413/250000)⟩, ⟨268, true, (114697/1000000)⟩, ⟨68, true, (115861/1000000)⟩, ⟨147, true, (141431/1000000)⟩, ⟨17, true, (146647/1000000)⟩, ⟨78, true, (180503/1000000)⟩, ⟨37, true, (187327/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [81, 58, 14, 77, 79, 26, 52], ⟨247, true, (1491/12500)⟩⟩, ⟨.polynomial 48, [72, 31, 13, 64, 71, 24, 41], ⟨479, true, (45459/250000)⟩⟩, ⟨.polynomial 14, [79, 7, 6], ⟨14, true, (190539/500000)⟩⟩, ⟨.polynomial 15, [47, 6, 62], ⟨48, true, (307887/1000000)⟩⟩, ⟨.polynomial 16, [12, 78, 73], ⟨234, true, (339709/1000000)⟩⟩, ⟨.polynomial 17, [4, 77, 31], ⟨245, true, (370297/1000000)⟩⟩, ⟨.polynomial 52, [80, 8, 65], ⟨248, true, (300697/1000000)⟩⟩, ⟨.polynomial 20, [4, 60], ⟨15, true, (136577/1000000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (136577/1000000)⟩, ⟨248, true, (300697/1000000)⟩, ⟨245, true, (370297/1000000)⟩, ⟨234, true, (339709/1000000)⟩, ⟨48, true, (307887/1000000)⟩, ⟨14, true, (190539/500000)⟩, ⟨479, true, (45459/250000)⟩, ⟨247, true, (1491/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [3], ⟨123, true, (339709/1000000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (873519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 53, 10, 17, 86, 23, 67], ⟨179, true, (5967/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [64, 37, 11, 88, 93, 6, 28], ⟨237, true, (90509/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [65, 38, 12, 89, 51, 86, 27], ⟨267, true, (139879/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [66, 39, 13, 90, 92, 6, 27], ⟨278, true, (88521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 83, 88, 22, 51, 21, 91], ⟨67, true, (107769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [66, 84, 89, 23, 6, 5], ⟨136, false, (579473/1000000)⟩⟩]
def state30 : List Endpoint := [⟨136, false, (579473/1000000)⟩, ⟨67, true, (107769/1000000)⟩, ⟨278, true, (88521/500000)⟩, ⟨267, true, (139879/1000000)⟩, ⟨237, true, (90509/500000)⟩, ⟨179, true, (5967/50000)⟩, ⟨134, false, (873519/1000000)⟩, ⟨123, true, (339709/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 85, 90, 24, 26, 52, 77], ⟨569, true, (66101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [67, 80, 18, 5, 11, 88, 78], ⟨457, true, (79143/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [68, 81, 19, 6, 33, 84, 1], ⟨567, true, (27293/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [68, 1, 91, 18, 70, 67], ⟨347, false, (265547/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [58, 1, 7, 92, 98, 31, 39], ⟨79, true, (151937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [69, 83, 87, 90, 84, 19, 44], ⟨679, true, (58479/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [6, 78, 86, 87, 58, 79, 5], ⟨579, true, (24811/200000)⟩⟩, ⟨.polynomial 27, [30, 2, 86], ⟨39, true, (54033/125000)⟩⟩]
def state31 : List Endpoint := [⟨39, true, (54033/125000)⟩, ⟨579, true, (24811/200000)⟩, ⟨679, true, (58479/500000)⟩, ⟨79, true, (151937/1000000)⟩, ⟨347, false, (265547/500000)⟩, ⟨567, true, (27293/200000)⟩, ⟨457, true, (79143/500000)⟩, ⟨569, true, (66101/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨39, true, (54033/125000)⟩, ⟨579, true, (24811/200000)⟩, ⟨679, true, (58479/500000)⟩, ⟨79, true, (151937/1000000)⟩, ⟨347, false, (265547/500000)⟩, ⟨567, true, (27293/200000)⟩, ⟨457, true, (79143/500000)⟩, ⟨67, true, (107769/1000000)⟩, ⟨278, true, (88521/500000)⟩, ⟨267, true, (139879/1000000)⟩, ⟨237, true, (90509/500000)⟩, ⟨179, true, (5967/50000)⟩, ⟨123, true, (339709/1000000)⟩, ⟨15, true, (136577/1000000)⟩, ⟨234, true, (339709/1000000)⟩, ⟨48, true, (307887/1000000)⟩, ⟨247, true, (1491/12500)⟩, ⟨57, true, (27197/250000)⟩, ⟨17, true, (146647/1000000)⟩, ⟨149, true, (143061/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 19, 20, 23, 24, 29, 33, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [62, 17, 6], ⟨45, true, (180037/500000)⟩⟩, ⟨.polynomial 30, [19, 8, 42], ⟨16, true, (43427/125000)⟩⟩, ⟨.polynomial 56, [9, 5, 4], ⟨69, true, (47083/125000)⟩⟩, ⟨.polynomial 32, [13, 60, 31], ⟨235, true, (213059/500000)⟩⟩, ⟨.polynomial 33, [20, 61, 10], ⟨245, true, (185283/500000)⟩⟩, ⟨.polynomial 34, [62, 14, 10], ⟨256, true, (5771/15625)⟩⟩, ⟨.polynomial 35, [63, 14, 33], ⟨258, true, (443619/1000000)⟩⟩, ⟨.polynomial 36, [57, 55, 18], ⟨139, true, (15267/50000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (15267/50000)⟩, ⟨258, true, (443619/1000000)⟩, ⟨256, true, (5771/15625)⟩, ⟨245, true, (185283/500000)⟩, ⟨235, true, (213059/500000)⟩, ⟨69, true, (47083/125000)⟩, ⟨16, true, (43427/125000)⟩, ⟨45, true, (180037/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [64, 27, 63, 54, 40], ⟨145, true, (63249/500000)⟩⟩, ⟨.polynomial 38, [8, 51, 22, 55, 35], ⟨59, true, (75471/500000)⟩⟩, ⟨.polynomial 4, [5, 52, 68, 56, 36], ⟨259, true, (217063/1000000)⟩⟩, ⟨.polynomial 39, [66, 53, 3, 2, 36], ⟨149, true, (8943/62500)⟩⟩, ⟨.polynomial 7, [71, 63, 6, 66, 43], ⟨236, true, (3079/20000)⟩⟩, ⟨.polynomial 8, [33, 70, 66, 79, 75, 9, 47], ⟨37, true, (937/5000)⟩⟩, ⟨.polynomial 41, [76, 7, 57, 80, 29, 71, 48], ⟨78, true, (90291/500000)⟩⟩, ⟨.polynomial 42, [13, 72, 56, 81, 22, 73, 38], ⟨17, true, (146707/1000000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (146707/1000000)⟩, ⟨78, true, (90291/500000)⟩, ⟨37, true, (937/5000)⟩, ⟨236, true, (3079/20000)⟩, ⟨149, true, (8943/62500)⟩, ⟨259, true, (217063/1000000)⟩, ⟨59, true, (75471/500000)⟩, ⟨145, true, (63249/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [46, 73, 57, 11, 61, 74, 39], ⟨147, true, (141513/1000000)⟩⟩, ⟨.polynomial 44, [24, 69, 57, 37, 2, 71, 21], ⟨68, true, (14487/125000)⟩⟩, ⟨.polynomial 45, [27, 70, 58, 32, 26, 72, 22], ⟨268, true, (57491/500000)⟩⟩, ⟨.polynomial 55, [76, 11, 20, 31, 8, 69, 44], ⟨279, true, (125833/1000000)⟩⟩, ⟨.polynomial 46, [86, 68, 77, 20, 42, 41, 55], ⟨57, true, (108907/1000000)⟩⟩, ⟨.polynomial 47, [87, 64, 14, 83, 85, 27, 58], ⟨247, true, (23871/200000)⟩⟩, ⟨.polynomial 48, [78, 33, 13, 70, 77, 23, 47], ⟨479, true, (90953/500000)⟩⟩, ⟨.polynomial 14, [85, 7, 6], ⟨14, true, (19061/50000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (19061/50000)⟩, ⟨479, true, (90953/500000)⟩, ⟨247, true, (23871/200000)⟩, ⟨57, true, (108907/1000000)⟩, ⟨279, true, (125833/1000000)⟩, ⟨268, true, (57491/500000)⟩, ⟨68, true, (14487/125000)⟩, ⟨147, true, (141513/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 15, [53, 6, 68], ⟨48, true, (153961/500000)⟩⟩, ⟨.polynomial 16, [12, 84, 79], ⟨234, true, (6799/20000)⟩⟩, ⟨.polynomial 17, [4, 83, 32], ⟨245, true, (370641/1000000)⟩⟩, ⟨.polynomial 52, [86, 8, 71], ⟨248, true, (150491/500000)⟩⟩, ⟨.polynomial 20, [4, 66], ⟨15, true, (34157/250000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (6799/20000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (436751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 59, 10, 17, 92, 23, 73], ⟨179, true, (119383/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (119383/1000000)⟩, ⟨134, false, (436751/500000)⟩, ⟨123, true, (6799/20000)⟩, ⟨15, true, (34157/250000)⟩, ⟨248, true, (150491/500000)⟩, ⟨245, true, (370641/1000000)⟩, ⟨234, true, (6799/20000)⟩, ⟨48, true, (153961/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [70, 38, 11, 94, 99, 6, 28], ⟨237, true, (7247/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [71, 39, 12, 95, 57, 92, 27], ⟨267, true, (27999/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 40, 13, 96, 98, 6, 27], ⟨278, true, (177189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 89, 94, 22, 57, 21, 97], ⟨67, true, (5389/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [72, 90, 95, 23, 6, 5], ⟨136, false, (579427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [73, 91, 96, 24, 26, 58, 83], ⟨569, true, (2066/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [73, 86, 18, 5, 11, 94, 84], ⟨457, true, (158373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [74, 87, 19, 6, 33, 90, 1], ⟨567, true, (17071/125000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (17071/125000)⟩, ⟨457, true, (158373/1000000)⟩, ⟨569, true, (2066/15625)⟩, ⟨136, false, (579427/1000000)⟩, ⟨67, true, (5389/50000)⟩, ⟨278, true, (177189/1000000)⟩, ⟨267, true, (27999/200000)⟩, ⟨237, true, (7247/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨567, true, (17071/125000)⟩, ⟨457, true, (158373/1000000)⟩, ⟨569, true, (2066/15625)⟩, ⟨136, false, (579427/1000000)⟩, ⟨67, true, (5389/50000)⟩, ⟨278, true, (177189/1000000)⟩, ⟨267, true, (27999/200000)⟩, ⟨237, true, (7247/40000)⟩, ⟨179, true, (119383/1000000)⟩, ⟨123, true, (6799/20000)⟩, ⟨15, true, (34157/250000)⟩, ⟨234, true, (6799/20000)⟩, ⟨48, true, (153961/500000)⟩, ⟨479, true, (90953/500000)⟩, ⟨247, true, (23871/200000)⟩, ⟨57, true, (108907/1000000)⟩, ⟨17, true, (146707/1000000)⟩, ⟨37, true, (937/5000)⟩, ⟨149, true, (8943/62500)⟩, ⟨59, true, (75471/500000)⟩, ⟨69, true, (47083/125000)⟩, ⟨579, true, (24811/200000)⟩, ⟨34, true, (747/2000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 17, 18, 19, 24, 26, 28, 30, 37, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [36, 1, 59, 14, 38, 35], ⟨347, false, (8298/15625)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [26, 1, 7, 60, 66, 20, 21], ⟨79, true, (30429/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [37, 51, 55, 58, 52, 15, 23], ⟨679, true, (7311/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [6, 46, 54, 55, 26, 47, 5], ⟨579, true, (124061/1000000)⟩⟩, ⟨.polynomial 27, [21, 2, 54], ⟨39, true, (86509/200000)⟩⟩, ⟨.polynomial 28, [69, 20, 6], ⟨45, true, (9007/25000)⟩⟩, ⟨.polynomial 30, [22, 10, 49], ⟨16, true, (347487/1000000)⟩⟩, ⟨.polynomial 56, [11, 5, 4], ⟨69, true, (376901/1000000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (376901/1000000)⟩, ⟨16, true, (347487/1000000)⟩, ⟨45, true, (9007/25000)⟩, ⟨39, true, (86509/200000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨679, true, (7311/62500)⟩, ⟨79, true, (30429/200000)⟩, ⟨347, false, (8298/15625)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [15, 67, 38], ⟨235, true, (17051/40000)⟩⟩, ⟨.polynomial 33, [23, 68, 10], ⟨245, true, (46341/125000)⟩⟩, ⟨.polynomial 34, [69, 16, 10], ⟨256, true, (369563/1000000)⟩⟩, ⟨.polynomial 35, [70, 16, 40], ⟨258, true, (221883/500000)⟩⟩, ⟨.polynomial 36, [64, 62, 20], ⟨139, true, (305383/1000000)⟩⟩, ⟨.polynomial 53, [71, 31, 70, 61, 47], ⟨145, true, (126507/1000000)⟩⟩, ⟨.polynomial 38, [8, 58, 24, 62, 42], ⟨59, true, (151021/1000000)⟩⟩, ⟨.polynomial 4, [5, 59, 75, 63, 43], ⟨259, true, (27139/125000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (27139/125000)⟩, ⟨59, true, (151021/1000000)⟩, ⟨145, true, (126507/1000000)⟩, ⟨139, true, (305383/1000000)⟩, ⟨258, true, (221883/500000)⟩, ⟨256, true, (369563/1000000)⟩, ⟨245, true, (46341/125000)⟩, ⟨235, true, (17051/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [73, 60, 3, 2, 43], ⟨149, true, (143099/1000000)⟩⟩, ⟨.polynomial 7, [78, 70, 6, 73, 50], ⟨236, true, (154023/1000000)⟩⟩, ⟨.polynomial 8, [40, 77, 73, 86, 82, 9, 54], ⟨37, true, (93711/500000)⟩⟩, ⟨.polynomial 41, [83, 7, 64, 87, 31, 78, 55], ⟨78, true, (2822/15625)⟩⟩, ⟨.polynomial 42, [13, 79, 63, 88, 24, 80, 45], ⟨17, true, (5869/40000)⟩⟩, ⟨.polynomial 54, [53, 80, 64, 11, 68, 81, 46], ⟨147, true, (141539/1000000)⟩⟩, ⟨.polynomial 44, [26, 76, 64, 44, 2, 78, 21], ⟨68, true, (28977/250000)⟩⟩, ⟨.polynomial 45, [29, 77, 65, 34, 28, 79, 22], ⟨268, true, (4603/40000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (4603/40000)⟩, ⟨68, true, (28977/250000)⟩, ⟨147, true, (141539/1000000)⟩, ⟨17, true, (5869/40000)⟩, ⟨78, true, (2822/15625)⟩, ⟨37, true, (93711/500000)⟩, ⟨236, true, (154023/1000000)⟩, ⟨149, true, (143099/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [83, 11, 20, 33, 8, 76, 51], ⟨279, true, (125889/1000000)⟩⟩, ⟨.polynomial 46, [93, 75, 84, 20, 49, 48, 62], ⟨57, true, (54471/500000)⟩⟩, ⟨.polynomial 47, [94, 71, 14, 90, 92, 27, 65], ⟨247, true, (5969/50000)⟩⟩, ⟨.polynomial 48, [85, 35, 13, 77, 84, 23, 54], ⟨479, true, (181929/1000000)⟩⟩, ⟨.polynomial 14, [92, 7, 6], ⟨14, true, (23829/62500)⟩⟩, ⟨.polynomial 15, [60, 6, 75], ⟨48, true, (153967/500000)⟩⟩, ⟨.polynomial 16, [12, 91, 86], ⟨234, true, (340023/1000000)⟩⟩, ⟨.polynomial 17, [4, 90, 32], ⟨245, true, (370753/1000000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (370753/1000000)⟩, ⟨234, true, (340023/1000000)⟩, ⟨48, true, (153967/500000)⟩, ⟨14, true, (23829/62500)⟩, ⟨479, true, (181929/1000000)⟩, ⟨247, true, (5969/50000)⟩, ⟨57, true, (54471/500000)⟩, ⟨279, true, (125889/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [93, 8, 78], ⟨248, true, (12043/40000)⟩⟩, ⟨.polynomial 20, [4, 73], ⟨15, true, (34161/250000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (340023/1000000)⟩⟩, ⟨.polynomial 24, [21], ⟨134, false, (873493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 66, 10, 17, 99, 23, 80], ⟨179, true, (119397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [77, 38, 11, 101, 106, 6, 28], ⟨237, true, (90611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [78, 39, 12, 102, 64, 99, 27], ⟨267, true, (14003/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [79, 40, 13, 103, 105, 6, 27], ⟨278, true, (44309/250000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (44309/250000)⟩, ⟨267, true, (14003/100000)⟩, ⟨237, true, (90611/500000)⟩, ⟨179, true, (119397/1000000)⟩, ⟨134, false, (873493/1000000)⟩, ⟨123, true, (340023/1000000)⟩, ⟨15, true, (34161/250000)⟩, ⟨248, true, (12043/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨278, true, (44309/250000)⟩, ⟨267, true, (14003/100000)⟩, ⟨237, true, (90611/500000)⟩, ⟨179, true, (119397/1000000)⟩, ⟨134, false, (873493/1000000)⟩, ⟨123, true, (340023/1000000)⟩, ⟨15, true, (34161/250000)⟩, ⟨245, true, (370753/1000000)⟩, ⟨234, true, (340023/1000000)⟩, ⟨48, true, (153967/500000)⟩, ⟨479, true, (181929/1000000)⟩, ⟨247, true, (5969/50000)⟩, ⟨57, true, (54471/500000)⟩, ⟨279, true, (125889/1000000)⟩, ⟨17, true, (5869/40000)⟩, ⟨37, true, (93711/500000)⟩, ⟨236, true, (154023/1000000)⟩, ⟨149, true, (143099/1000000)⟩, ⟨259, true, (27139/125000)⟩, ⟨59, true, (151021/1000000)⟩, ⟨256, true, (369563/1000000)⟩, ⟨69, true, (376901/1000000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 29, 32, 36, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 57, 62, 16, 25, 15, 65], ⟨67, true, (107783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [40, 58, 63, 17, 6, 5], ⟨136, false, (57941/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [41, 59, 64, 18, 20, 26, 51], ⟨569, true, (132231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [41, 54, 16, 5, 10, 62, 52], ⟨457, true, (158401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [42, 55, 17, 6, 24, 58, 1], ⟨567, true, (136599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [42, 1, 65, 16, 44, 41], ⟨347, false, (66383/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [32, 1, 7, 66, 72, 25, 27], ⟨79, true, (76103/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 57, 61, 64, 58, 17, 29], ⟨679, true, (58491/500000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (58491/500000)⟩, ⟨79, true, (76103/500000)⟩, ⟨347, false, (66383/125000)⟩, ⟨567, true, (136599/1000000)⟩, ⟨457, true, (158401/1000000)⟩, ⟨569, true, (132231/1000000)⟩, ⟨136, false, (57941/100000)⟩, ⟨67, true, (107783/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [6, 52, 60, 61, 32, 53, 5], ⟨579, true, (124063/1000000)⟩⟩, ⟨.polynomial 27, [24, 2, 60], ⟨39, true, (108157/250000)⟩⟩, ⟨.polynomial 28, [75, 22, 6], ⟨45, true, (360343/1000000)⟩⟩, ⟨.polynomial 30, [25, 10, 55], ⟨16, true, (86877/250000)⟩⟩, ⟨.polynomial 56, [11, 5, 4], ⟨69, true, (376971/1000000)⟩⟩, ⟨.polynomial 32, [15, 73, 44], ⟨235, true, (213161/500000)⟩⟩, ⟨.polynomial 33, [25, 74, 10], ⟨245, true, (370781/1000000)⟩⟩, ⟨.polynomial 34, [75, 16, 10], ⟨256, true, (369629/1000000)⟩⟩]
def state43 : List Endpoint := [⟨256, true, (369629/1000000)⟩, ⟨245, true, (370781/1000000)⟩, ⟨235, true, (213161/500000)⟩, ⟨69, true, (376971/1000000)⟩, ⟨16, true, (86877/250000)⟩, ⟨45, true, (360343/1000000)⟩, ⟨39, true, (108157/250000)⟩, ⟨579, true, (124063/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [76, 16, 46], ⟨258, true, (443813/1000000)⟩⟩, ⟨.polynomial 36, [70, 68, 20], ⟨139, true, (305397/1000000)⟩⟩, ⟨.polynomial 53, [77, 35, 76, 67, 53], ⟨145, true, (126511/1000000)⟩⟩, ⟨.polynomial 38, [8, 64, 25, 68, 48], ⟨59, true, (30209/200000)⟩⟩, ⟨.polynomial 4, [5, 65, 81, 69, 49], ⟨259, true, (27141/125000)⟩⟩, ⟨.polynomial 7, [83, 75, 5, 78, 55], ⟨236, true, (30809/200000)⟩⟩, ⟨.polynomial 8, [45, 82, 78, 91, 87, 8, 59], ⟨37, true, (46857/250000)⟩⟩, ⟨.polynomial 41, [88, 6, 69, 92, 32, 83, 60], ⟨78, true, (180617/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (180617/1000000)⟩, ⟨37, true, (46857/250000)⟩, ⟨236, true, (30809/200000)⟩, ⟨259, true, (27141/125000)⟩, ⟨59, true, (30209/200000)⟩, ⟨145, true, (126511/1000000)⟩, ⟨139, true, (305397/1000000)⟩, ⟨258, true, (443813/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 42, [12, 84, 68, 93, 23, 85, 50], ⟨17, true, (14673/100000)⟩⟩, ⟨.polynomial 44, [24, 80, 68, 48, 1, 82, 19], ⟨68, true, (14489/125000)⟩⟩, ⟨.polynomial 45, [27, 81, 69, 34, 26, 83, 20], ⟨268, true, (3597/31250)⟩⟩, ⟨.polynomial 55, [87, 9, 18, 32, 6, 80, 55], ⟨279, true, (125907/1000000)⟩⟩, ⟨.polynomial 46, [97, 79, 88, 18, 53, 52, 66], ⟨57, true, (13619/125000)⟩⟩, ⟨.polynomial 47, [98, 75, 12, 94, 96, 25, 69], ⟨247, true, (29847/250000)⟩⟩, ⟨.polynomial 15, [62, 4, 77], ⟨48, true, (153969/500000)⟩⟩, ⟨.polynomial 16, [9, 93, 88], ⟨234, true, (68009/200000)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (68009/200000)⟩, ⟨48, true, (153969/500000)⟩, ⟨247, true, (29847/250000)⟩, ⟨57, true, (13619/125000)⟩, ⟨279, true, (125907/1000000)⟩, ⟨268, true, (3597/31250)⟩, ⟨68, true, (14489/125000)⟩, ⟨17, true, (14673/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨234, true, (68009/200000)⟩, ⟨48, true, (153969/500000)⟩, ⟨247, true, (29847/250000)⟩, ⟨57, true, (13619/125000)⟩, ⟨279, true, (125907/1000000)⟩, ⟨268, true, (3597/31250)⟩, ⟨17, true, (14673/100000)⟩, ⟨37, true, (46857/250000)⟩, ⟨236, true, (30809/200000)⟩, ⟨259, true, (27141/125000)⟩, ⟨59, true, (30209/200000)⟩, ⟨145, true, (126511/1000000)⟩, ⟨139, true, (305397/1000000)⟩, ⟨258, true, (443813/1000000)⟩, ⟨256, true, (369629/1000000)⟩, ⟨235, true, (213161/500000)⟩, ⟨69, true, (376971/1000000)⟩, ⟨457, true, (158401/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨27, true, (10349/100000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 28, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 17, [2, 51, 17], ⟨245, true, (370789/1000000)⟩⟩, ⟨.polynomial 52, [54, 6, 41], ⟨248, true, (18819/62500)⟩⟩, ⟨.polynomial 23, [2], ⟨123, true, (68009/200000)⟩⟩, ⟨.polynomial 24, [14], ⟨134, false, (873489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [39, 30, 7, 11, 59, 16, 42], ⟨179, true, (119401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [39, 22, 8, 61, 66, 5, 20], ⟨237, true, (45309/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [40, 23, 9, 62, 28, 59, 20], ⟨267, true, (140041/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [41, 24, 10, 63, 65, 5, 20], ⟨278, true, (177251/1000000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (177251/1000000)⟩, ⟨267, true, (140041/1000000)⟩, ⟨237, true, (45309/250000)⟩, ⟨179, true, (119401/1000000)⟩, ⟨134, false, (873489/1000000)⟩, ⟨123, true, (68009/200000)⟩, ⟨248, true, (18819/62500)⟩, ⟨245, true, (370789/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 56, 61, 16, 28, 15, 64], ⟨67, true, (13473/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [41, 57, 62, 17, 6, 5], ⟨136, false, (144851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [42, 58, 63, 18, 19, 29, 52], ⟨569, true, (132233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [42, 54, 15, 5, 10, 61, 53], ⟨457, true, (15841/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [43, 55, 16, 6, 26, 58, 1], ⟨567, true, (4269/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [43, 1, 64, 15, 45, 42], ⟨347, false, (265531/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [35, 1, 7, 65, 71, 24, 30], ⟨79, true, (4757/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 52, 59, 60, 34, 53, 4], ⟨579, true, (3877/31250)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (3877/31250)⟩, ⟨79, true, (4757/31250)⟩, ⟨347, false, (265531/500000)⟩, ⟨567, true, (4269/31250)⟩, ⟨457, true, (15841/100000)⟩, ⟨569, true, (132233/1000000)⟩, ⟨136, false, (144851/250000)⟩, ⟨67, true, (13473/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [23, 1, 59], ⟨39, true, (108163/250000)⟩⟩, ⟨.polynomial 30, [23, 8, 54], ⟨16, true, (173757/500000)⟩⟩, ⟨.polynomial 32, [12, 69, 44], ⟨235, true, (13323/31250)⟩⟩, ⟨.polynomial 33, [21, 70, 7], ⟨245, true, (185399/500000)⟩⟩, ⟨.polynomial 34, [71, 13, 7], ⟨256, true, (369649/1000000)⟩⟩, ⟨.polynomial 35, [72, 13, 46], ⟨258, true, (110957/250000)⟩⟩, ⟨.polynomial 36, [67, 65, 17], ⟨139, true, (305401/1000000)⟩⟩, ⟨.polynomial 4, [3, 61, 75, 65, 47], ⟨259, true, (217133/1000000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (217133/1000000)⟩, ⟨139, true, (305401/1000000)⟩, ⟨258, true, (110957/250000)⟩, ⟨256, true, (369649/1000000)⟩, ⟨245, true, (185399/500000)⟩, ⟨235, true, (13323/31250)⟩, ⟨16, true, (173757/500000)⟩, ⟨39, true, (108163/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 7, [77, 70, 3, 72, 52], ⟨236, true, (38513/250000)⟩⟩, ⟨.polynomial 42, [7, 76, 62, 85, 16, 77, 46], ⟨17, true, (36683/250000)⟩⟩, ⟨.polynomial 45, [19, 73, 62, 26, 18, 74, 12], ⟨268, true, (115113/1000000)⟩⟩, ⟨.polynomial 55, [78, 4, 11, 24, 3, 72, 50], ⟨279, true, (15739/125000)⟩⟩, ⟨.polynomial 46, [88, 71, 79, 11, 48, 47, 59], ⟨57, true, (21791/200000)⟩⟩, ⟨.polynomial 47, [89, 68, 7, 85, 87, 17, 62], ⟨247, true, (11939/100000)⟩⟩, ⟨.polynomial 51, [4, 21, 67], ⟨16, true, (86879/250000)⟩⟩, ⟨.polynomial 16, [6, 84, 79], ⟨234, true, (85013/250000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (85013/250000)⟩, ⟨16, true, (86879/250000)⟩, ⟨247, true, (11939/100000)⟩, ⟨57, true, (21791/200000)⟩, ⟨279, true, (15739/125000)⟩, ⟨268, true, (115113/1000000)⟩, ⟨17, true, (36683/250000)⟩, ⟨236, true, (38513/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨234, true, (85013/250000)⟩, ⟨16, true, (86879/250000)⟩, ⟨247, true, (11939/100000)⟩, ⟨57, true, (21791/200000)⟩, ⟨279, true, (15739/125000)⟩, ⟨268, true, (115113/1000000)⟩, ⟨17, true, (36683/250000)⟩, ⟨236, true, (38513/250000)⟩, ⟨259, true, (217133/1000000)⟩, ⟨258, true, (110957/250000)⟩, ⟨256, true, (369649/1000000)⟩, ⟨235, true, (13323/31250)⟩, ⟨457, true, (15841/100000)⟩, ⟨67, true, (13473/125000)⟩, ⟨48, true, (153969/500000)⟩, ⟨34, true, (747/2000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨256, false, (583173/1000000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨578, true, (173577/1000000)⟩, ⟨357, true, (1521/10000)⟩, ⟨146, true, (86589/500000)⟩, ⟨456, false, (279297/1000000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 20, 23, 33, 50, 51, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 17, [2, 41, 12], ⟨245, true, (927/2500)⟩⟩, ⟨.polynomial 52, [44, 6, 33], ⟨248, true, (301113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [29, 14, 5, 48, 52, 2, 13], ⟨237, true, (181241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [30, 15, 6, 49, 21, 46, 13], ⟨267, true, (35011/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [31, 16, 7, 50, 51, 2, 13], ⟨278, true, (35451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [31, 43, 48, 12, 13, 21, 39], ⟨569, true, (66117/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [31, 41, 10, 3, 5, 46, 40], ⟨457, true, (39603/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [32, 42, 11, 4, 17, 43, 1], ⟨567, true, (136611/1000000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (136611/1000000)⟩, ⟨457, true, (39603/250000)⟩, ⟨569, true, (66117/500000)⟩, ⟨278, true, (35451/200000)⟩, ⟨267, true, (35011/250000)⟩, ⟨237, true, (181241/1000000)⟩, ⟨248, true, (301113/1000000)⟩, ⟨245, true, (927/2500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [32, 1, 49, 10, 34, 31], ⟨347, false, (531061/1000000)⟩⟩, ⟨.polynomial 32, [6, 50, 29], ⟨235, true, (426341/1000000)⟩⟩, ⟨.polynomial 33, [12, 51, 3], ⟨245, true, (185401/500000)⟩⟩, ⟨.polynomial 34, [52, 7, 3], ⟨256, true, (73931/200000)⟩⟩, ⟨.polynomial 35, [53, 7, 31], ⟨258, true, (55479/125000)⟩⟩, ⟨.polynomial 7, [56, 49, 1, 51, 35], ⟨236, true, (77027/500000)⟩⟩, ⟨.polynomial 41, [60, 1, 45, 63, 28, 55, 38], ⟨78, true, (9031/50000)⟩⟩, ⟨.polynomial 54, [36, 56, 44, 4, 48, 57, 32], ⟨147, true, (141551/1000000)⟩⟩]
def state51 : List Endpoint := [⟨147, true, (141551/1000000)⟩, ⟨78, true, (9031/50000)⟩, ⟨236, true, (77027/500000)⟩, ⟨258, true, (55479/125000)⟩, ⟨256, true, (73931/200000)⟩, ⟨245, true, (185401/500000)⟩, ⟨235, true, (426341/1000000)⟩, ⟨347, false, (531061/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨147, true, (141551/1000000)⟩, ⟨78, true, (9031/50000)⟩, ⟨236, true, (77027/500000)⟩, ⟨235, true, (426341/1000000)⟩, ⟨347, false, (531061/1000000)⟩, ⟨278, true, (35451/200000)⟩, ⟨267, true, (35011/250000)⟩, ⟨234, true, (85013/250000)⟩, ⟨16, true, (86879/250000)⟩, ⟨17, true, (36683/250000)⟩, ⟨67, true, (13473/125000)⟩, ⟨34, true, (747/2000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 6, 7, 11, 12, 16, 17, 22, 29, 31, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 66] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [10, 18, 12, 11, 1, 19, 4], ⟨68, true, (115913/1000000)⟩⟩, ⟨.polynomial 45, [7, 19, 13, 8, 6, 20, 5], ⟨268, true, (28779/250000)⟩⟩, ⟨.polynomial 14, [28, 11, 2], ⟨14, true, (381283/1000000)⟩⟩, ⟨.polynomial 52, [26, 1, 19], ⟨248, true, (75279/250000)⟩⟩]
def state52 : List Endpoint := [⟨248, true, (75279/250000)⟩, ⟨14, true, (381283/1000000)⟩, ⟨268, true, (28779/250000)⟩, ⟨68, true, (115913/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-381283/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-426341/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-75279/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-77027/500000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-86879/250000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-36683/250000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-115913/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-9031/50000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (381283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((381283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (426341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((426341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (75279/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((75279/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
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
  · have he := hb (⟨236, true, (77027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((77027/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (86879/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((86879/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (36683/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((36683/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (115913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((115913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (9031/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((9031/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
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

def terminalBox : Box := [((123923/1000000),(476757/1000000)), ((7747/62500),(224501/500000)), ((275117/500000),(874331/1000000)), ((136641/250000),(863209/1000000)), ((136641/250000),(863209/1000000)), ((136641/250000),(874209/1000000)), ((640311/1000000),(874359/1000000)), ((104963/500000),(633911/1000000)), ((374021/1000000),(155769/250000)), ((372581/1000000),(669101/1000000)), ((144461/200000),1), ((123923/1000000),(422127/1000000)), ((7747/62500),(31657/55000)), ((28743/40000),1)]

def box0 : Box := [((31/251),(123803/250000)), ((31/251),(225077/500000)), ((274923/500000),(220/251)), ((544593/1000000),(220/251)), ((267493/500000),(869769/1000000)), ((267493/500000),(43769/50000)), ((20641/50000),(220/251)), ((18321/100000),(161721/250000)), ((31/251),(629477/1000000)), ((133663/500000),(184509/250000)), ((719381/1000000),1), ((31/251),(532949/1000000)), ((31/251),(31657/55000)), ((176523/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(123803/250000)⟩, ⟨1,1,false,(225077/500000)⟩, ⟨1,2,true,(274923/500000)⟩, ⟨2,11,false,(532949/1000000)⟩, ⟨3,10,true,(719381/1000000)⟩, ⟨4,4,false,(869769/1000000)⟩, ⟨5,3,true,(544593/1000000)⟩, ⟨6,5,false,(43769/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(29931/62500)), ((31/251),(225077/500000)), ((274923/500000),(220/251)), ((544593/1000000),(220/251)), ((267493/500000),(869769/1000000)), ((267493/500000),(43769/50000)), ((462199/1000000),(220/251)), ((207017/1000000),(161721/250000)), ((39031/200000),(629477/1000000)), ((2433/8000),(449/625)), ((719381/1000000),1), ((31/251),(532949/1000000)), ((31/251),(31657/55000)), ((353971/500000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(353971/500000)⟩, ⟨7,7,true,(20459/100000)⟩, ⟨8,0,false,(29931/62500)⟩, ⟨8,6,true,(462199/1000000)⟩, ⟨9,8,true,(39031/200000)⟩, ⟨10,9,false,(449/625)⟩, ⟨11,7,true,(207017/1000000)⟩, ⟨12,9,true,(2433/8000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(29931/62500)), ((12369/100000),(225077/500000)), ((274923/500000),(87631/100000)), ((544593/1000000),(869769/1000000)), ((267493/500000),(869769/1000000)), ((544593/1000000),(43769/50000)), ((633233/1000000),(220/251)), ((207017/1000000),(161721/250000)), ((341647/1000000),(629477/1000000)), ((2433/8000),(449/625)), ((719381/1000000),1), ((31/251),(532949/1000000)), ((12369/100000),(31657/55000)), ((353971/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(341647/1000000)⟩, ⟨14,6,true,(633233/1000000)⟩, ⟨15,3,false,(43769/50000)⟩, ⟨15,5,true,(544593/1000000)⟩, ⟨16,2,false,(87631/100000)⟩, ⟨17,12,true,(12369/100000)⟩, ⟨18,1,true,(12369/100000)⟩, ⟨19,3,false,(869769/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7723/62500),(29931/62500)), ((123701/1000000),(449969/1000000)), ((275021/500000),(87631/100000)), ((544593/1000000),(869769/1000000)), ((544593/1000000),(869769/1000000)), ((544593/1000000),(43769/50000)), ((633233/1000000),(220/251)), ((207017/1000000),(161721/250000)), ((341647/1000000),(629477/1000000)), ((2433/8000),(449/625)), ((719381/1000000),1), ((12357/100000),(526147/1000000)), ((123701/1000000),(31657/55000)), ((353971/500000),1)]
def cutGroup3 : List Cut := [⟨19,4,true,(544593/1000000)⟩, ⟨20,0,true,(7723/62500)⟩, ⟨21,1,true,(123701/1000000)⟩, ⟨22,12,true,(123701/1000000)⟩, ⟨23,11,true,(12357/100000)⟩, ⟨1,1,false,(449969/1000000)⟩, ⟨1,2,true,(275021/500000)⟩, ⟨2,11,false,(526147/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7723/62500),(7459/15625)), ((123701/1000000),(449969/1000000)), ((275021/500000),(875369/1000000)), ((545623/1000000),(869769/1000000)), ((544593/1000000),(863961/1000000)), ((544593/1000000),(874369/1000000)), ((633233/1000000),(875369/1000000)), ((207017/1000000),(161721/250000)), ((341647/1000000),(629477/1000000)), ((2433/8000),(449/625)), ((720893/1000000),1), ((12357/100000),(526147/1000000)), ((123701/1000000),(31657/55000)), ((717441/1000000),1)]
def cutGroup4 : List Cut := [⟨3,2,false,(875369/1000000)⟩, ⟨3,10,true,(720893/1000000)⟩, ⟨4,4,false,(863961/1000000)⟩, ⟨5,3,true,(545623/1000000)⟩, ⟨6,5,false,(874369/1000000)⟩, ⟨6,13,true,(717441/1000000)⟩, ⟨24,6,false,(875369/1000000)⟩, ⟨8,0,false,(7459/15625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((7723/62500),(7459/15625)), ((123701/1000000),(449969/1000000)), ((275021/500000),(875369/1000000)), ((545623/1000000),(869769/1000000)), ((544593/1000000),(863961/1000000)), ((544593/1000000),(874369/1000000)), ((633233/1000000),(875369/1000000)), ((41709/200000),(639939/1000000)), ((184271/500000),(313053/500000)), ((360761/1000000),(42459/62500)), ((720893/1000000),1), ((12357/100000),(89197/200000)), ((123701/1000000),(31657/55000)), ((717441/1000000),1)]
def cutGroup5 : List Cut := [⟨25,8,false,(313053/500000)⟩, ⟨25,11,false,(89197/200000)⟩, ⟨10,9,false,(42459/62500)⟩, ⟨11,7,true,(41709/200000)⟩, ⟨12,9,true,(76047/250000)⟩, ⟨26,9,true,(360761/1000000)⟩, ⟨27,7,false,(639939/1000000)⟩, ⟨13,8,true,(184271/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((30931/250000),(7459/15625)), ((123893/1000000),(449969/1000000)), ((275021/500000),(875343/1000000)), ((545623/1000000),(863961/1000000)), ((544593/1000000),(863961/1000000)), ((545623/1000000),(874369/1000000)), ((319777/500000),(875369/1000000)), ((41709/200000),(639939/1000000)), ((184271/500000),(313053/500000)), ((360761/1000000),(42459/62500)), ((720893/1000000),1), ((30931/250000),(89197/200000)), ((123893/1000000),(31657/55000)), ((717441/1000000),1)]
def cutGroup6 : List Cut := [⟨14,6,true,(319777/500000)⟩, ⟨15,5,true,(545623/1000000)⟩, ⟨28,0,true,(30931/250000)⟩, ⟨29,11,true,(30931/250000)⟩, ⟨16,2,false,(875343/1000000)⟩, ⟨17,12,true,(123893/1000000)⟩, ⟨18,1,true,(123893/1000000)⟩, ⟨19,3,false,(863961/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1547/12500),(7459/15625)), ((123893/1000000),(224501/500000)), ((275117/500000),(874359/1000000)), ((545623/1000000),(863961/1000000)), ((545623/1000000),(863209/1000000)), ((545623/1000000),(874369/1000000)), ((319777/500000),(875369/1000000)), ((41709/200000),(639939/1000000)), ((184271/500000),(313053/500000)), ((360761/1000000),(42459/62500)), ((144461/200000),1), ((1547/12500),(89197/200000)), ((123893/1000000),(31657/55000)), ((717441/1000000),1)]
def cutGroup7 : List Cut := [⟨19,4,true,(545623/1000000)⟩, ⟨20,0,true,(1547/12500)⟩, ⟨23,11,true,(1547/12500)⟩, ⟨1,1,false,(224501/500000)⟩, ⟨1,2,true,(275117/500000)⟩, ⟨3,2,false,(874359/1000000)⟩, ⟨3,10,true,(144461/200000)⟩, ⟨4,4,false,(863209/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((1547/12500),(476757/1000000)), ((123893/1000000),(224501/500000)), ((275117/500000),(874359/1000000)), ((136641/250000),(863961/1000000)), ((545623/1000000),(863209/1000000)), ((545623/1000000),(874209/1000000)), ((319777/500000),(874359/1000000)), ((41709/200000),(639939/1000000)), ((184271/500000),(155769/250000)), ((360761/1000000),(669101/1000000)), ((144461/200000),1), ((1547/12500),(422127/1000000)), ((123893/1000000),(31657/55000)), ((28743/40000),1)]
def cutGroup8 : List Cut := [⟨5,3,true,(136641/250000)⟩, ⟨6,5,false,(874209/1000000)⟩, ⟨6,13,true,(28743/40000)⟩, ⟨24,6,false,(874359/1000000)⟩, ⟨8,0,false,(476757/1000000)⟩, ⟨25,8,false,(155769/250000)⟩, ⟨25,11,false,(422127/1000000)⟩, ⟨10,9,false,(669101/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123923/1000000),(476757/1000000)), ((123893/1000000),(224501/500000)), ((275117/500000),(874359/1000000)), ((136641/250000),(863961/1000000)), ((545623/1000000),(863209/1000000)), ((136641/250000),(874209/1000000)), ((640311/1000000),(874359/1000000)), ((104963/500000),(633911/1000000)), ((374021/1000000),(155769/250000)), ((372581/1000000),(669101/1000000)), ((144461/200000),1), ((123923/1000000),(422127/1000000)), ((123893/1000000),(31657/55000)), ((28743/40000),1)]
def cutGroup9 : List Cut := [⟨11,7,true,(104963/500000)⟩, ⟨26,9,true,(372581/1000000)⟩, ⟨27,7,false,(633911/1000000)⟩, ⟨13,8,true,(374021/1000000)⟩, ⟨14,6,true,(640311/1000000)⟩, ⟨15,5,true,(136641/250000)⟩, ⟨28,0,true,(123923/1000000)⟩, ⟨29,11,true,(123923/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨16,2,false,(874331/1000000)⟩, ⟨17,12,true,(7747/62500)⟩, ⟨18,1,true,(7747/62500)⟩, ⟨19,3,false,(863209/1000000)⟩, ⟨19,4,true,(136641/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-35987068183/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-87232823641/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-354110571889/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((251301074147/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((71261373577/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-12426237883/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-101740549133/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-629524781067/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2448248469/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((7529760067/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((10981706121/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10628304903/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1775576453/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨478, false, (231388755497/500000000000)⟩, ⟨458, false, (373205063441/1000000000000)⟩, ⟨145, false, (113359/250000)⟩, ⟨136, false, (632152377299/1000000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨248, false, (20239063179/31250000000)⟩, ⟨124, false, (109105691/125000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨123, false, (655988075211/1000000000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨16, false, (328009658337/500000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨48, false, (369643/500000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨39, false, (9210400156557/11000000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (211883597073/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (136641/250000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨34, true, (178237223997/500000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨24, true, (11019387327/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (231388755497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((231388755497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (373205063441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((373205063441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (113359/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((113359/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (632152377299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((632152377299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (515957348359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((515957348359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (434078213/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((434078213/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (45293397703/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((45293397703/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (20239063179/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((20239063179/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109105691/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109105691/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (40316468427/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((40316468427/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (750379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((750379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (655988075211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((655988075211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (647733906211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((647733906211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (328009658337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((328009658337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (369643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((369643/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375143/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375143/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (161269161119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((161269161119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (9210400156557/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((9210400156557/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (436476364197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((436476364197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (211883597073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-211883597073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32950801/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32950801/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (54702565297/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-54702565297/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (22183531573/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-22183531573/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (136641/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-136641/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (54848430181/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-54848430181/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (178237223997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-178237223997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44080836719/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44080836719/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11019387327/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11019387327/62500000000))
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (4,7,0,2,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (4,5,9,7,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (-1,[157, 24]), (1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(-1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (1,[17, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 4 2 6 7 8
def clause : Clause := [[(-1,[267, 348]), (-1,[678, 234]), (-1,[278, 346]), (1,[268, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(-1,[257, 139]), (-1,[579, 123]), (1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (4,7,0,2,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 41, 37], ⟨456, false, (133467/500000)⟩⟩, ⟨.polynomial 1, [65, 38, 64, 42, 7], ⟨36, true, (185813/1000000)⟩⟩, ⟨.polynomial 2, [73, 27, 62, 52, 18], ⟨247, true, (20327/200000)⟩⟩, ⟨.polynomial 3, [55, 44, 54, 45, 16], ⟨146, true, (178117/1000000)⟩⟩, ⟨.polynomial 4, [57, 27, 53, 32, 6], ⟨259, true, (6501/50000)⟩⟩, ⟨.polynomial 5, [48, 28, 43, 33, 7], ⟨359, true, (84709/500000)⟩⟩, ⟨.polynomial 6, [48, 28, 41, 2, 9], ⟨147, true, (64151/500000)⟩⟩, ⟨.polynomial 7, [58, 44, 55, 48, 6], ⟨236, true, (25921/200000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (25921/200000)⟩, ⟨147, true, (64151/500000)⟩, ⟨359, true, (84709/500000)⟩, ⟨259, true, (6501/50000)⟩, ⟨146, true, (178117/1000000)⟩, ⟨247, true, (20327/200000)⟩, ⟨36, true, (185813/1000000)⟩, ⟨456, false, (133467/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 55, 48, 78, 68, 63, 17], ⟨37, true, (4197/25000)⟩⟩, ⟨.polynomial 9, [70, 56, 2, 79, 69, 58, 18], ⟨17, true, (63233/500000)⟩⟩, ⟨.polynomial 10, [45, 5, 41, 59, 44, 57, 22], ⟨179, true, (47341/500000)⟩⟩, ⟨.polynomial 11, [83, 40, 74, 62, 81, 52, 23], ⟨46, true, (25339/250000)⟩⟩, ⟨.polynomial 12, [74, 34, 71, 8, 72, 36, 26], ⟨457, true, (2371/25000)⟩⟩, ⟨.polynomial 13, [56, 35, 43, 46, 51, 40, 18], ⟨567, true, (51303/500000)⟩⟩, ⟨.polynomial 14, [78, 35, 74, 46, 5, 40, 18], ⟨68, true, (27819/250000)⟩⟩, ⟨.polynomial 15, [13, 3, 56], ⟨34, true, (380169/1000000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (380169/1000000)⟩, ⟨68, true, (27819/250000)⟩, ⟨567, true, (51303/500000)⟩, ⟨457, true, (2371/25000)⟩, ⟨46, true, (25339/250000)⟩, ⟨179, true, (47341/500000)⟩, ⟨17, true, (63233/500000)⟩, ⟨37, true, (4197/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 72, 47], ⟨39, true, (8847/25000)⟩⟩, ⟨.polynomial 17, [77, 7, 10], ⟨14, true, (43471/125000)⟩⟩, ⟨.polynomial 18, [6, 3, 44], ⟨48, true, (9551/31250)⟩⟩, ⟨.polynomial 19, [11, 70, 60], ⟨234, true, (63121/200000)⟩⟩, ⟨.polynomial 20, [17, 67, 7], ⟨245, true, (11579/40000)⟩⟩, ⟨.polynomial 21, [68, 66, 7], ⟨256, true, (144303/500000)⟩⟩, ⟨.polynomial 22, [57, 53, 11], ⟨139, true, (140341/500000)⟩⟩, ⟨.polynomial 23, [24], ⟨258, true, (185397/500000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (185397/500000)⟩, ⟨139, true, (140341/500000)⟩, ⟨256, true, (144303/500000)⟩, ⟨245, true, (11579/40000)⟩, ⟨234, true, (63121/200000)⟩, ⟨48, true, (9551/31250)⟩, ⟨14, true, (43471/125000)⟩, ⟨39, true, (8847/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 31], ⟨247, true, (3199/31250)⟩⟩, ⟨.polynomial 25, [7, 43], ⟨15, true, (64237/500000)⟩⟩, ⟨.polynomial 26, [69, 30], ⟨457, true, (34571/250000)⟩⟩, ⟨.polynomial 27, [67, 33], ⟨357, true, (9717/62500)⟩⟩, ⟨.polynomial 28, [53, 29], ⟨578, true, (2769/15625)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (63121/200000)⟩⟩, ⟨.polynomial 30, [72], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 31, [74], ⟨135, false, (721/1000)⟩⟩]
def state3 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (63121/200000)⟩, ⟨578, true, (2769/15625)⟩, ⟨357, true, (9717/62500)⟩, ⟨457, true, (34571/250000)⟩, ⟨15, true, (64237/500000)⟩, ⟨247, true, (3199/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [50, 5, 91, 92, 100, 83, 10], ⟨267, true, (303/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [51, 6, 92, 93, 99, 83, 9], ⟨278, true, (19983/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [51, 27, 24, 94, 106, 14, 4], ⟨237, true, (79057/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 76, 86, 27, 102, 26, 95], ⟨67, true, (103751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [49, 77, 87, 28, 47, 44], ⟨126, false, (716389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [50, 78, 88, 29, 7, 42], ⟨136, false, (143387/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [51, 79, 89, 30, 33, 32, 66], ⟨569, true, (109287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [51, 11, 86, 4, 109, 102], ⟨57, true, (10451/100000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (10451/100000)⟩, ⟨569, true, (109287/1000000)⟩, ⟨136, false, (143387/250000)⟩, ⟨126, false, (716389/1000000)⟩, ⟨67, true, (103751/1000000)⟩, ⟨237, true, (79057/500000)⟩, ⟨278, true, (19983/125000)⟩, ⟨267, true, (303/2500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨57, true, (10451/100000)⟩, ⟨569, true, (109287/1000000)⟩, ⟨136, false, (143387/250000)⟩, ⟨126, false, (716389/1000000)⟩, ⟨67, true, (103751/1000000)⟩, ⟨237, true, (79057/500000)⟩, ⟨278, true, (19983/125000)⟩, ⟨267, true, (303/2500)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (63121/200000)⟩, ⟨578, true, (2769/15625)⟩, ⟨357, true, (9717/62500)⟩, ⟨15, true, (64237/500000)⟩, ⟨247, true, (3199/31250)⟩, ⟨139, true, (140341/500000)⟩, ⟨256, true, (144303/500000)⟩, ⟨245, true, (11579/40000)⟩, ⟨234, true, (63121/200000)⟩, ⟨48, true, (9551/31250)⟩, ⟨14, true, (43471/125000)⟩, ⟨39, true, (8847/25000)⟩, ⟨34, true, (380169/1000000)⟩, ⟨46, true, (25339/250000)⟩, ⟨359, true, (84709/500000)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨39, false, (9210400156557/11000000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (136641/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨24, true, (11019387327/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 34, 36, 40, 44, 45, 46, 49, 50, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 91, 92, 94, 97, 98, 100, 103, 105, 106, 109, 110, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [32, 12, 61, 5, 70, 21, 67], ⟨79, true, (31333/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [33, 13, 62, 6, 63, 54], ⟨157, true, (17667/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [34, 14, 63, 7, 62, 17, 43], ⟨179, true, (5813/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [34, 51, 62, 8, 20, 61, 48], ⟨457, true, (70201/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [35, 52, 63, 9, 20, 56, 5], ⟨567, true, (60337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [35, 1, 66, 19, 77, 25, 18], ⟨17, true, (135359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [35, 52, 58, 62, 81, 80, 79], ⟨26, true, (63607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [36, 53, 59, 63, 29, 76], ⟨36, true, (95339/500000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (95339/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨17, true, (135359/1000000)⟩, ⟨567, true, (60337/500000)⟩, ⟨457, true, (70201/500000)⟩, ⟨179, true, (5813/50000)⟩, ⟨157, true, (17667/125000)⟩, ⟨79, true, (31333/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [37, 54, 60, 64, 40, 38], ⟨256, false, (287341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [38, 55, 61, 65, 19, 73, 71], ⟨126, true, (371103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 8, 60, 22, 85, 83, 82], ⟨27, true, (103747/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 51, 60, 61, 68, 36], ⟨147, true, (35353/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 52, 61, 62, 36, 53, 13], ⟨579, true, (108031/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [39, 52, 56, 57, 31, 18, 78], ⟨236, true, (7541/50000)⟩⟩, ⟨.polynomial 32, [6, 37, 70], ⟨34, true, (192517/500000)⟩⟩, ⟨.polynomial 33, [83, 15, 11], ⟨45, true, (42239/125000)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (42239/125000)⟩, ⟨34, true, (192517/500000)⟩, ⟨236, true, (7541/50000)⟩, ⟨579, true, (108031/1000000)⟩, ⟨147, true, (35353/250000)⟩, ⟨27, true, (103747/1000000)⟩, ⟨126, true, (371103/1000000)⟩, ⟨256, false, (287341/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [84, 10, 4], ⟨14, true, (369771/1000000)⟩⟩, ⟨.polynomial 35, [11, 21, 57], ⟨16, true, (33211/100000)⟩⟩, ⟨.polynomial 36, [4, 81, 74], ⟨234, true, (16841/50000)⟩⟩, ⟨.polynomial 37, [24, 80, 31], ⟨235, true, (203293/500000)⟩⟩, ⟨.polynomial 38, [34, 81, 16], ⟨245, true, (33577/100000)⟩⟩, ⟨.polynomial 39, [82, 28, 16], ⟨256, true, (167437/500000)⟩⟩, ⟨.polynomial 40, [83, 28, 33], ⟨258, true, (1344/3125)⟩⟩, ⟨.polynomial 41, [73, 71, 20], ⟨139, true, (15113/50000)⟩⟩]
def state7 : List Endpoint := [⟨139, true, (15113/50000)⟩, ⟨258, true, (1344/3125)⟩, ⟨256, true, (167437/500000)⟩, ⟨245, true, (33577/100000)⟩, ⟨235, true, (203293/500000)⟩, ⟨234, true, (16841/50000)⟩, ⟨16, true, (33211/100000)⟩, ⟨14, true, (369771/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [9, 76, 93, 80, 53], ⟨36, true, (191677/1000000)⟩⟩, ⟨.polynomial 42, [6, 77, 5, 81, 54], ⟨236, true, (76321/500000)⟩⟩, ⟨.polynomial 43, [10, 67, 39, 71, 35], ⟨59, true, (8859/62500)⟩⟩, ⟨.polynomial 4, [6, 68, 89, 72, 36], ⟨259, true, (656/3125)⟩⟩, ⟨.polynomial 5, [86, 69, 81, 73, 37], ⟨359, true, (251047/1000000)⟩⟩, ⟨.polynomial 44, [86, 70, 5, 76, 37], ⟨149, true, (36193/250000)⟩⟩, ⟨.polynomial 45, [92, 98, 28, 104, 91, 13, 66], ⟨127, true, (143109/1000000)⟩⟩, ⟨.polynomial 46, [82, 99, 71, 16, 81, 54, 66], ⟨367, true, (11859/125000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (11859/125000)⟩, ⟨127, true, (143109/1000000)⟩, ⟨149, true, (36193/250000)⟩, ⟨359, true, (251047/1000000)⟩, ⟨259, true, (656/3125)⟩, ⟨59, true, (8859/62500)⟩, ⟨236, true, (76321/500000)⟩, ⟨36, true, (191677/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [17, 93, 87, 105, 100, 12, 62], ⟨37, true, (190391/1000000)⟩⟩, ⟨.polynomial 47, [101, 10, 75, 106, 52, 94, 63], ⟨78, true, (182331/1000000)⟩⟩, ⟨.polynomial 48, [16, 95, 74, 107, 38, 96, 25], ⟨17, true, (73179/500000)⟩⟩, ⟨.polynomial 49, [76, 49, 5, 96, 80, 4, 44], ⟨279, true, (23721/200000)⟩⟩, ⟨.polynomial 50, [40, 90, 75, 21, 2, 92, 63], ⟨68, true, (60483/500000)⟩⟩, ⟨.polynomial 51, [44, 91, 76, 18, 43, 93, 64], ⟨268, true, (27843/250000)⟩⟩, ⟨.polynomial 52, [111, 80, 15, 106, 109, 34, 72], ⟨247, true, (14589/125000)⟩⟩, ⟨.polynomial 53, [97, 36, 86, 87, 96, 26, 47], ⟨479, true, (82987/500000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (82987/500000)⟩, ⟨247, true, (14589/125000)⟩, ⟨268, true, (27843/250000)⟩, ⟨68, true, (60483/500000)⟩, ⟨279, true, (23721/200000)⟩, ⟨17, true, (73179/500000)⟩, ⟨78, true, (182331/1000000)⟩, ⟨37, true, (190391/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨479, true, (82987/500000)⟩, ⟨247, true, (14589/125000)⟩, ⟨268, true, (27843/250000)⟩, ⟨68, true, (60483/500000)⟩, ⟨279, true, (23721/200000)⟩, ⟨17, true, (73179/500000)⟩, ⟨37, true, (190391/1000000)⟩, ⟨367, true, (11859/125000)⟩, ⟨359, true, (251047/1000000)⟩, ⟨259, true, (656/3125)⟩, ⟨59, true, (8859/62500)⟩, ⟨236, true, (76321/500000)⟩, ⟨36, true, (191677/1000000)⟩, ⟨139, true, (15113/50000)⟩, ⟨258, true, (1344/3125)⟩, ⟨256, true, (167437/500000)⟩, ⟨235, true, (203293/500000)⟩, ⟨45, true, (42239/125000)⟩, ⟨147, true, (35353/250000)⟩, ⟨27, true, (103747/1000000)⟩, ⟨126, true, (371103/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨457, true, (70201/500000)⟩, ⟨79, true, (31333/250000)⟩, ⟨57, true, (10451/100000)⟩, ⟨126, false, (716389/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨46, true, (25339/250000)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨39, false, (9210400156557/11000000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 28, 29, 30, 31, 33, 36, 39, 40, 43, 48, 49, 51, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [12, 30, 59], ⟨34, true, (386033/1000000)⟩⟩, ⟨.polynomial 17, [69, 6, 19], ⟨14, true, (38077/100000)⟩⟩, ⟨.polynomial 18, [32, 5, 51], ⟨48, true, (157661/500000)⟩⟩, ⟨.polynomial 54, [71, 27, 3], ⟨49, true, (192153/500000)⟩⟩, ⟨.polynomial 19, [15, 69, 63], ⟨234, true, (169321/500000)⟩⟩, ⟨.polynomial 20, [6, 68, 28], ⟨245, true, (175057/500000)⟩⟩, ⟨.polynomial 55, [71, 8, 55], ⟨248, true, (74343/250000)⟩⟩, ⟨.polynomial 56, [66, 14, 57], ⟨347, true, (35109/125000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (35109/125000)⟩, ⟨248, true, (74343/250000)⟩, ⟨245, true, (175057/500000)⟩, ⟨234, true, (169321/500000)⟩, ⟨49, true, (192153/500000)⟩, ⟨48, true, (157661/500000)⟩, ⟨14, true, (38077/100000)⟩, ⟨34, true, (386033/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [63, 15, 54], ⟨136, true, (35109/125000)⟩⟩, ⟨.polynomial 25, [7, 51], ⟨15, true, (70333/500000)⟩⟩, ⟨.polynomial 27, [2, 45], ⟨357, true, (31303/200000)⟩⟩, ⟨.polynomial 29, [6], ⟨123, true, (169321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [55, 66, 36, 18, 29, 73, 63], ⟨457, true, (148043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [55, 0, 38, 81, 87, 8, 29], ⟨237, true, (89003/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [56, 1, 39, 82, 36, 79, 29], ⟨267, true, (67861/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [57, 2, 40, 83, 86, 8, 29], ⟨278, true, (174707/1000000)⟩⟩]
def state11 : List Endpoint := [⟨278, true, (174707/1000000)⟩, ⟨267, true, (67861/500000)⟩, ⟨237, true, (89003/500000)⟩, ⟨457, true, (148043/1000000)⟩, ⟨123, true, (169321/500000)⟩, ⟨357, true, (31303/200000)⟩, ⟨15, true, (70333/500000)⟩, ⟨136, true, (35109/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 75, 81, 27, 35, 22, 84], ⟨67, true, (54263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [56, 76, 82, 28, 5, 51], ⟨136, false, (1782/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [57, 77, 83, 29, 27, 26, 69], ⟨569, true, (132479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [57, 8, 82, 5, 92, 88], ⟨57, true, (20951/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 9, 83, 6, 82, 33, 67], ⟨179, true, (23787/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [58, 75, 25, 7, 15, 82, 72], ⟨457, true, (30853/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [59, 76, 26, 8, 37, 78, 3], ⟨567, true, (66171/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [59, 1, 86, 24, 93, 19, 33], ⟨79, true, (143817/1000000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (143817/1000000)⟩, ⟨567, true, (66171/500000)⟩, ⟨457, true, (30853/200000)⟩, ⟨179, true, (23787/200000)⟩, ⟨57, true, (20951/200000)⟩, ⟨569, true, (132479/1000000)⟩, ⟨136, false, (1782/3125)⟩, ⟨67, true, (54263/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 2,1, true⟩, [45, 1, 9, 87, 88, 44], ⟨127, true, (3597/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 71, 10, 0, 34, 72, 6], ⟨579, true, (116107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [61, 78, 82, 85, 25, 95], ⟨36, true, (95941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [62, 79, 83, 86, 81, 27, 1], ⟨679, true, (14091/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 74, 35, 83, 36, 75, 9], ⟨579, true, (62607/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [61, 74, 78, 79, 24, 15, 95], ⟨236, true, (159447/1000000)⟩⟩, ⟨.polynomial 32, [3, 60, 89], ⟨34, true, (193119/500000)⟩⟩, ⟨.polynomial 58, [37, 7, 85], ⟨39, true, (53401/125000)⟩⟩]
def state13 : List Endpoint := [⟨39, true, (53401/125000)⟩, ⟨34, true, (193119/500000)⟩, ⟨236, true, (159447/1000000)⟩, ⟨579, true, (62607/500000)⟩, ⟨679, true, (14091/125000)⟩, ⟨36, true, (95941/500000)⟩, ⟨579, true, (116107/1000000)⟩, ⟨127, true, (3597/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨39, true, (53401/125000)⟩, ⟨34, true, (193119/500000)⟩, ⟨236, true, (159447/1000000)⟩, ⟨579, true, (62607/500000)⟩, ⟨679, true, (14091/125000)⟩, ⟨79, true, (143817/1000000)⟩, ⟨567, true, (66171/500000)⟩, ⟨457, true, (30853/200000)⟩, ⟨179, true, (23787/200000)⟩, ⟨57, true, (20951/200000)⟩, ⟨67, true, (54263/500000)⟩, ⟨278, true, (174707/1000000)⟩, ⟨267, true, (67861/500000)⟩, ⟨237, true, (89003/500000)⟩, ⟨123, true, (169321/500000)⟩, ⟨357, true, (31303/200000)⟩, ⟨15, true, (70333/500000)⟩, ⟨136, true, (35109/125000)⟩, ⟨347, true, (35109/125000)⟩, ⟨48, true, (157661/500000)⟩, ⟨247, true, (14589/125000)⟩, ⟨17, true, (73179/500000)⟩, ⟨359, true, (251047/1000000)⟩, ⟨27, true, (103747/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨46, true, (25339/250000)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 29, 33, 37, 40, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [65, 9, 7], ⟨45, true, (17601/50000)⟩⟩, ⟨.polynomial 35, [22, 11, 45], ⟨16, true, (86971/250000)⟩⟩, ⟨.polynomial 59, [12, 7, 6], ⟨69, true, (365071/1000000)⟩⟩, ⟨.polynomial 36, [5, 65, 60], ⟨234, true, (345447/1000000)⟩⟩, ⟨.polynomial 37, [17, 64, 19], ⟨235, true, (427521/1000000)⟩⟩, ⟨.polynomial 38, [25, 65, 12], ⟨245, true, (363977/1000000)⟩⟩, ⟨.polynomial 39, [66, 18, 12], ⟨256, true, (45133/125000)⟩⟩, ⟨.polynomial 40, [67, 18, 35], ⟨258, true, (444923/1000000)⟩⟩]
def state14 : List Endpoint := [⟨258, true, (444923/1000000)⟩, ⟨256, true, (45133/125000)⟩, ⟨245, true, (363977/1000000)⟩, ⟨235, true, (427521/1000000)⟩, ⟨234, true, (345447/1000000)⟩, ⟨69, true, (365071/1000000)⟩, ⟨16, true, (86971/250000)⟩, ⟨45, true, (17601/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [61, 60, 16], ⟨139, true, (60987/200000)⟩⟩, ⟨.polynomial 1, [10, 63, 75, 66, 43], ⟨36, true, (47981/250000)⟩⟩, ⟨.polynomial 43, [9, 55, 26, 59, 37], ⟨59, true, (149737/1000000)⟩⟩, ⟨.polynomial 4, [5, 56, 72, 60, 38], ⟨259, true, (218493/1000000)⟩⟩, ⟨.polynomial 46, [29, 77, 56, 13, 65, 41, 52], ⟨367, true, (95253/1000000)⟩⟩, ⟨.polynomial 8, [14, 73, 31, 83, 78, 8, 48], ⟨37, true, (38819/200000)⟩⟩, ⟨.polynomial 47, [79, 6, 60, 84, 33, 74, 49], ⟨78, true, (46467/250000)⟩⟩, ⟨.polynomial 48, [13, 75, 59, 85, 25, 76, 39], ⟨17, true, (151859/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (151859/1000000)⟩, ⟨78, true, (46467/250000)⟩, ⟨37, true, (38819/200000)⟩, ⟨367, true, (95253/1000000)⟩, ⟨259, true, (218493/1000000)⟩, ⟨59, true, (149737/1000000)⟩, ⟨36, true, (47981/250000)⟩, ⟨139, true, (60987/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 60, [46, 76, 60, 10, 64, 77, 40], ⟨147, true, (29033/200000)⟩⟩, ⟨.polynomial 50, [27, 73, 60, 18, 2, 74, 49], ⟨68, true, (61341/500000)⟩⟩, ⟨.polynomial 51, [30, 74, 61, 14, 29, 75, 50], ⟨268, true, (118219/1000000)⟩⟩, ⟨.polynomial 61, [79, 10, 22, 33, 7, 72, 45], ⟨279, true, (63163/500000)⟩⟩, ⟨.polynomial 62, [90, 72, 80, 20, 43, 42, 56], ⟨57, true, (109509/1000000)⟩⟩, ⟨.polynomial 52, [91, 67, 13, 86, 89, 28, 60], ⟨247, true, (119759/1000000)⟩⟩, ⟨.polynomial 53, [81, 30, 73, 74, 80, 25, 48], ⟨479, true, (183549/1000000)⟩⟩, ⟨.polynomial 15, [13, 52, 80], ⟨34, true, (9657/25000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (9657/25000)⟩, ⟨479, true, (183549/1000000)⟩, ⟨247, true, (119759/1000000)⟩, ⟨57, true, (109509/1000000)⟩, ⟨279, true, (63163/500000)⟩, ⟨268, true, (118219/1000000)⟩, ⟨68, true, (61341/500000)⟩, ⟨147, true, (29033/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [89, 8, 7], ⟨14, true, (48753/125000)⟩⟩, ⟨.polynomial 18, [54, 7, 72], ⟨48, true, (158519/500000)⟩⟩, ⟨.polynomial 20, [4, 86, 33], ⟨245, true, (22939/62500)⟩⟩, ⟨.polynomial 55, [89, 8, 74], ⟨248, true, (304219/1000000)⟩⟩, ⟨.polynomial 56, [85, 15, 76], ⟨347, true, (281253/1000000)⟩⟩, ⟨.polynomial 57, [82, 16, 73], ⟨136, true, (281253/1000000)⟩⟩, ⟨.polynomial 25, [5, 71], ⟨15, true, (28817/200000)⟩⟩, ⟨.polynomial 27, [2, 65], ⟨357, true, (19591/125000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (19591/125000)⟩, ⟨15, true, (28817/200000)⟩, ⟨136, true, (281253/1000000)⟩, ⟨347, true, (281253/1000000)⟩, ⟨248, true, (304219/1000000)⟩, ⟨245, true, (22939/62500)⟩, ⟨48, true, (158519/500000)⟩, ⟨14, true, (48753/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [28], ⟨123, true, (345447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 1, 12, 19, 97, 24, 78], ⟨179, true, (59793/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [75, 41, 13, 99, 105, 30, 29], ⟨237, true, (184083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [76, 42, 14, 100, 60, 97, 28], ⟨267, true, (34957/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [77, 43, 15, 101, 104, 8, 28], ⟨278, true, (179593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [75, 94, 99, 39, 60, 23, 102], ⟨67, true, (109057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [76, 95, 100, 40, 5, 71], ⟨136, false, (569263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [77, 96, 101, 41, 27, 61, 88], ⟨569, true, (133709/1000000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (133709/1000000)⟩, ⟨136, false, (569263/1000000)⟩, ⟨67, true, (109057/1000000)⟩, ⟨278, true, (179593/1000000)⟩, ⟨267, true, (34957/250000)⟩, ⟨237, true, (184083/1000000)⟩, ⟨179, true, (59793/500000)⟩, ⟨123, true, (345447/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨569, true, (133709/1000000)⟩, ⟨136, false, (569263/1000000)⟩, ⟨67, true, (109057/1000000)⟩, ⟨278, true, (179593/1000000)⟩, ⟨267, true, (34957/250000)⟩, ⟨237, true, (184083/1000000)⟩, ⟨179, true, (59793/500000)⟩, ⟨123, true, (345447/1000000)⟩, ⟨357, true, (19591/125000)⟩, ⟨15, true, (28817/200000)⟩, ⟨136, true, (281253/1000000)⟩, ⟨347, true, (281253/1000000)⟩, ⟨245, true, (22939/62500)⟩, ⟨48, true, (158519/500000)⟩, ⟨34, true, (9657/25000)⟩, ⟨479, true, (183549/1000000)⟩, ⟨247, true, (119759/1000000)⟩, ⟨57, true, (109509/1000000)⟩, ⟨279, true, (63163/500000)⟩, ⟨17, true, (151859/1000000)⟩, ⟨37, true, (38819/200000)⟩, ⟨367, true, (95253/1000000)⟩, ⟨59, true, (149737/1000000)⟩, ⟨256, true, (45133/125000)⟩, ⟨234, true, (345447/1000000)⟩, ⟨69, true, (365071/1000000)⟩, ⟨579, true, (62607/500000)⟩, ⟨359, true, (251047/1000000)⟩, ⟨27, true, (103747/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨46, true, (25339/250000)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 29, 33, 36, 37, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [41, 57, 18, 5, 12, 64, 54], ⟨457, true, (79137/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [42, 58, 19, 6, 24, 60, 1], ⟨567, true, (136209/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [31, 0, 6, 67, 74, 24, 27], ⟨79, true, (150833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [42, 58, 62, 65, 17, 74], ⟨36, true, (191933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 59, 63, 66, 61, 19, 30], ⟨679, true, (59103/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [6, 54, 26, 63, 32, 55, 5], ⟨579, true, (12547/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [42, 54, 58, 59, 30, 11, 74], ⟨236, true, (32407/200000)⟩⟩, ⟨.polynomial 32, [3, 41, 69], ⟨34, true, (386289/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (386289/1000000)⟩, ⟨236, true, (32407/200000)⟩, ⟨579, true, (12547/100000)⟩, ⟨679, true, (59103/500000)⟩, ⟨36, true, (191933/1000000)⟩, ⟨79, true, (150833/1000000)⟩, ⟨567, true, (136209/1000000)⟩, ⟨457, true, (79137/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [28, 5, 65], ⟨39, true, (54741/125000)⟩⟩, ⟨.polynomial 33, [79, 26, 8], ⟨45, true, (360783/1000000)⟩⟩, ⟨.polynomial 35, [29, 12, 59], ⟨16, true, (88479/250000)⟩⟩, ⟨.polynomial 59, [13, 8, 6], ⟨69, true, (23631/62500)⟩⟩, ⟨.polynomial 36, [5, 79, 74], ⟨234, true, (69607/200000)⟩⟩, ⟨.polynomial 37, [18, 78, 21], ⟨235, true, (433811/1000000)⟩⟩, ⟨.polynomial 38, [30, 79, 13], ⟨245, true, (371033/1000000)⟩⟩, ⟨.polynomial 39, [80, 19, 13], ⟨256, true, (369037/1000000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (369037/1000000)⟩, ⟨245, true, (371033/1000000)⟩, ⟨235, true, (433811/1000000)⟩, ⟨234, true, (69607/200000)⟩, ⟨69, true, (23631/62500)⟩, ⟨16, true, (88479/250000)⟩, ⟨45, true, (360783/1000000)⟩, ⟨39, true, (54741/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [81, 19, 49], ⟨258, true, (449809/1000000)⟩⟩, ⟨.polynomial 41, [75, 74, 23], ⟨139, true, (152793/500000)⟩⟩, ⟨.polynomial 1, [10, 77, 89, 80, 57], ⟨36, true, (38387/200000)⟩⟩, ⟨.polynomial 63, [4, 81, 86, 83, 62], ⟨456, true, (9333/100000)⟩⟩, ⟨.polynomial 43, [10, 70, 29, 74, 52], ⟨59, true, (959/6250)⟩⟩, ⟨.polynomial 4, [6, 71, 87, 75, 53], ⟨259, true, (220637/1000000)⟩⟩, ⟨.polynomial 46, [32, 92, 71, 14, 80, 56, 67], ⟨367, true, (95307/1000000)⟩⟩, ⟨.polynomial 8, [15, 88, 34, 98, 93, 9, 63], ⟨37, true, (195113/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (195113/1000000)⟩, ⟨367, true, (95307/1000000)⟩, ⟨259, true, (220637/1000000)⟩, ⟨59, true, (959/6250)⟩, ⟨456, true, (9333/100000)⟩, ⟨36, true, (38387/200000)⟩, ⟨139, true, (152793/500000)⟩, ⟨258, true, (449809/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [94, 7, 75, 99, 37, 89, 64], ⟨78, true, (9341/50000)⟩⟩, ⟨.polynomial 48, [14, 90, 74, 100, 27, 91, 54], ⟨17, true, (153163/1000000)⟩⟩, ⟨.polynomial 60, [61, 91, 75, 11, 79, 92, 55], ⟨147, true, (146307/1000000)⟩⟩, ⟨.polynomial 50, [29, 88, 75, 19, 2, 89, 64], ⟨68, true, (61479/500000)⟩⟩, ⟨.polynomial 51, [32, 89, 76, 15, 31, 90, 65], ⟨268, true, (120307/1000000)⟩⟩, ⟨.polynomial 61, [94, 11, 23, 36, 7, 87, 60], ⟨279, true, (127991/1000000)⟩⟩, ⟨.polynomial 62, [105, 87, 95, 21, 58, 57, 71], ⟨57, true, (55419/500000)⟩⟩, ⟨.polynomial 11, [107, 11, 102, 98, 106, 93, 73], ⟨46, true, (101397/1000000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (101397/1000000)⟩, ⟨57, true, (55419/500000)⟩, ⟨279, true, (127991/1000000)⟩, ⟨268, true, (120307/1000000)⟩, ⟨68, true, (61479/500000)⟩, ⟨147, true, (146307/1000000)⟩, ⟨17, true, (153163/1000000)⟩, ⟨78, true, (9341/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨46, true, (101397/1000000)⟩, ⟨57, true, (55419/500000)⟩, ⟨279, true, (127991/1000000)⟩, ⟨268, true, (120307/1000000)⟩, ⟨68, true, (61479/500000)⟩, ⟨147, true, (146307/1000000)⟩, ⟨17, true, (153163/1000000)⟩, ⟨37, true, (195113/1000000)⟩, ⟨367, true, (95307/1000000)⟩, ⟨259, true, (220637/1000000)⟩, ⟨59, true, (959/6250)⟩, ⟨456, true, (9333/100000)⟩, ⟨36, true, (38387/200000)⟩, ⟨139, true, (152793/500000)⟩, ⟨258, true, (449809/1000000)⟩, ⟨256, true, (369037/1000000)⟩, ⟨235, true, (433811/1000000)⟩, ⟨234, true, (69607/200000)⟩, ⟨69, true, (23631/62500)⟩, ⟨236, true, (32407/200000)⟩, ⟨579, true, (12547/100000)⟩, ⟨457, true, (79137/500000)⟩, ⟨179, true, (59793/500000)⟩, ⟨359, true, (251047/1000000)⟩, ⟨27, true, (103747/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 25, 26, 31, 38, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 52, [69, 46, 14, 64, 67, 21, 39], ⟨247, true, (120703/1000000)⟩⟩, ⟨.polynomial 53, [59, 23, 51, 52, 58, 21, 28], ⟨479, true, (184047/1000000)⟩⟩, ⟨.polynomial 15, [14, 2, 58], ⟨34, true, (96583/250000)⟩⟩, ⟨.polynomial 17, [67, 9, 8], ⟨14, true, (39247/100000)⟩⟩, ⟨.polynomial 18, [4, 8, 51], ⟨48, true, (63471/200000)⟩⟩, ⟨.polynomial 20, [4, 64, 26], ⟨245, true, (371977/1000000)⟩⟩, ⟨.polynomial 55, [67, 9, 53], ⟨248, true, (306307/1000000)⟩⟩, ⟨.polynomial 64, [63, 60, 18], ⟨345, true, (27933/100000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (27933/100000)⟩, ⟨248, true, (306307/1000000)⟩, ⟨245, true, (371977/1000000)⟩, ⟨48, true, (63471/200000)⟩, ⟨14, true, (39247/100000)⟩, ⟨34, true, (96583/250000)⟩, ⟨479, true, (184047/1000000)⟩, ⟨247, true, (120703/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [64, 16, 56], ⟨347, true, (281307/1000000)⟩⟩, ⟨.polynomial 57, [61, 17, 53], ⟨136, true, (281307/1000000)⟩⟩, ⟨.polynomial 25, [6, 51], ⟨15, true, (36247/250000)⟩⟩, ⟨.polynomial 27, [2, 45], ⟨357, true, (78379/500000)⟩⟩, ⟨.polynomial 29, [29], ⟨123, true, (69607/200000)⟩⟩, ⟨.polynomial 31, [5], ⟨135, false, (72067/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 2, 15, 21, 77, 27, 59], ⟨179, true, (119991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [56, 36, 16, 79, 85, 32, 31], ⟨237, true, (92977/500000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (92977/500000)⟩, ⟨179, true, (119991/1000000)⟩, ⟨135, false, (72067/100000)⟩, ⟨123, true, (69607/200000)⟩, ⟨357, true, (78379/500000)⟩, ⟨15, true, (36247/250000)⟩, ⟨136, true, (281307/1000000)⟩, ⟨347, true, (281307/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [57, 37, 17, 80, 42, 77, 31], ⟨267, true, (14119/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [58, 38, 18, 81, 84, 10, 31], ⟨278, true, (181091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 74, 79, 37, 42, 25, 82], ⟨67, true, (27301/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 75, 80, 38, 6, 52], ⟨136, false, (142223/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [58, 76, 81, 39, 14, 12], ⟨456, true, (93513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [59, 77, 82, 40, 30, 44, 70], ⟨569, true, (134017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [59, 10, 81, 6, 82, 76], ⟨157, true, (17743/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [59, 74, 25, 7, 17, 15, 72], ⟨457, true, (159357/1000000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (159357/1000000)⟩, ⟨157, true, (17743/125000)⟩, ⟨569, true, (134017/1000000)⟩, ⟨456, true, (93513/1000000)⟩, ⟨136, false, (142223/250000)⟩, ⟨67, true, (27301/250000)⟩, ⟨278, true, (181091/1000000)⟩, ⟨267, true, (14119/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [60, 75, 26, 8, 39, 77, 2], ⟨567, true, (1099/8000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [50, 0, 8, 84, 91, 35, 43], ⟨79, true, (30797/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [60, 5, 79, 82, 23, 91], ⟨36, true, (191943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [61, 6, 80, 83, 78, 25, 47], ⟨679, true, (118361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 5, 80, 16, 98, 97, 96], ⟨27, true, (12969/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 73, 37, 81, 52, 74, 7], ⟨579, true, (62771/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [61, 73, 77, 78, 47, 14, 92], ⟨236, true, (40733/250000)⟩⟩, ⟨.polynomial 32, [4, 31, 87], ⟨34, true, (19317/50000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (19317/50000)⟩, ⟨236, true, (40733/250000)⟩, ⟨579, true, (62771/500000)⟩, ⟨27, true, (12969/125000)⟩, ⟨679, true, (118361/1000000)⟩, ⟨36, true, (191943/1000000)⟩, ⟨79, true, (30797/200000)⟩, ⟨567, true, (1099/8000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (19317/50000)⟩, ⟨236, true, (40733/250000)⟩, ⟨579, true, (62771/500000)⟩, ⟨27, true, (12969/125000)⟩, ⟨679, true, (118361/1000000)⟩, ⟨79, true, (30797/200000)⟩, ⟨567, true, (1099/8000)⟩, ⟨457, true, (159357/1000000)⟩, ⟨456, true, (93513/1000000)⟩, ⟨67, true, (27301/250000)⟩, ⟨278, true, (181091/1000000)⟩, ⟨267, true, (14119/100000)⟩, ⟨237, true, (92977/500000)⟩, ⟨179, true, (119991/1000000)⟩, ⟨135, false, (72067/100000)⟩, ⟨123, true, (69607/200000)⟩, ⟨357, true, (78379/500000)⟩, ⟨15, true, (36247/250000)⟩, ⟨136, true, (281307/1000000)⟩, ⟨347, true, (281307/1000000)⟩, ⟨48, true, (63471/200000)⟩, ⟨247, true, (120703/1000000)⟩, ⟨46, true, (101397/1000000)⟩, ⟨57, true, (55419/500000)⟩, ⟨17, true, (153163/1000000)⟩, ⟨37, true, (195113/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 31, 32, 33, 38, 39, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [25, 5, 51], ⟨39, true, (221049/500000)⟩⟩, ⟨.polynomial 33, [64, 24, 8], ⟨45, true, (72639/200000)⟩⟩, ⟨.polynomial 35, [26, 11, 46], ⟨16, true, (355367/1000000)⟩⟩, ⟨.polynomial 59, [12, 8, 7], ⟨69, true, (7631/20000)⟩⟩, ⟨.polynomial 36, [5, 64, 60], ⟨234, true, (87233/250000)⟩⟩, ⟨.polynomial 37, [17, 63, 21], ⟨235, true, (6808/15625)⟩⟩, ⟨.polynomial 38, [27, 64, 13], ⟨245, true, (18653/50000)⟩⟩, ⟨.polynomial 39, [65, 18, 13], ⟨256, true, (74313/200000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (74313/200000)⟩, ⟨245, true, (18653/50000)⟩, ⟨235, true, (6808/15625)⟩, ⟨234, true, (87233/250000)⟩, ⟨69, true, (7631/20000)⟩, ⟨16, true, (355367/1000000)⟩, ⟨45, true, (72639/200000)⟩, ⟨39, true, (221049/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [66, 18, 37], ⟨258, true, (451307/1000000)⟩⟩, ⟨.polynomial 0, [65, 62, 17], ⟨345, true, (279513/1000000)⟩⟩, ⟨.polynomial 41, [62, 61, 23], ⟨139, true, (305991/1000000)⟩⟩, ⟨.polynomial 1, [11, 64, 75, 67, 45], ⟨36, true, (38389/200000)⟩⟩, ⟨.polynomial 63, [5, 68, 72, 2, 50], ⟨456, true, (46847/500000)⟩⟩, ⟨.polynomial 43, [11, 58, 30, 62, 41], ⟨59, true, (154447/1000000)⟩⟩, ⟨.polynomial 4, [7, 59, 73, 63, 42], ⟨259, true, (221253/1000000)⟩⟩, ⟨.polynomial 5, [5, 60, 69, 64, 43], ⟨359, true, (125601/500000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (125601/500000)⟩, ⟨259, true, (221253/1000000)⟩, ⟨59, true, (154447/1000000)⟩, ⟨456, true, (46847/500000)⟩, ⟨36, true, (38389/200000)⟩, ⟨139, true, (305991/1000000)⟩, ⟨345, true, (279513/1000000)⟩, ⟨258, true, (451307/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [34, 79, 60, 16, 68, 38, 56], ⟨367, true, (3813/40000)⟩⟩, ⟨.polynomial 8, [17, 75, 36, 85, 80, 11, 52], ⟨37, true, (195409/1000000)⟩⟩, ⟨.polynomial 47, [81, 9, 64, 86, 38, 76, 53], ⟨78, true, (93541/500000)⟩⟩, ⟨.polynomial 48, [16, 77, 63, 87, 28, 78, 45], ⟨17, true, (153489/1000000)⟩⟩, ⟨.polynomial 60, [50, 78, 64, 13, 68, 79, 46], ⟨147, true, (29327/200000)⟩⟩, ⟨.polynomial 50, [30, 76, 64, 21, 2, 77, 53], ⟨68, true, (123041/1000000)⟩⟩, ⟨.polynomial 51, [33, 77, 65, 17, 32, 78, 54], ⟨268, true, (15123/125000)⟩⟩, ⟨.polynomial 61, [81, 12, 25, 38, 8, 75, 37], ⟨279, true, (128667/1000000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (128667/1000000)⟩, ⟨268, true, (15123/125000)⟩, ⟨68, true, (123041/1000000)⟩, ⟨147, true, (29327/200000)⟩, ⟨17, true, (153489/1000000)⟩, ⟨78, true, (93541/500000)⟩, ⟨37, true, (195409/1000000)⟩, ⟨367, true, (3813/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [92, 75, 82, 23, 27, 8, 60], ⟨57, true, (55689/500000)⟩⟩, ⟨.polynomial 11, [94, 12, 89, 85, 93, 81, 62], ⟨46, true, (50721/500000)⟩⟩, ⟨.polynomial 52, [94, 72, 17, 89, 92, 33, 65], ⟨247, true, (120977/1000000)⟩⟩, ⟨.polynomial 53, [17, 40, 77, 78, 84, 29, 41], ⟨479, true, (184443/1000000)⟩⟩, ⟨.polynomial 15, [16, 2, 84], ⟨34, true, (386387/1000000)⟩⟩, ⟨.polynomial 17, [92, 9, 8], ⟨14, true, (98281/250000)⟩⟩, ⟨.polynomial 18, [4, 8, 77], ⟨48, true, (317483/1000000)⟩⟩, ⟨.polynomial 20, [4, 89, 38], ⟨245, true, (186667/500000)⟩⟩]
def state30 : List Endpoint := [⟨245, true, (186667/500000)⟩, ⟨48, true, (317483/1000000)⟩, ⟨14, true, (98281/250000)⟩, ⟨34, true, (386387/1000000)⟩, ⟨479, true, (184443/1000000)⟩, ⟨247, true, (120977/1000000)⟩, ⟨46, true, (50721/500000)⟩, ⟨57, true, (55689/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [92, 9, 79], ⟨248, true, (38373/125000)⟩⟩, ⟨.polynomial 64, [89, 86, 20], ⟨345, true, (139847/500000)⟩⟩, ⟨.polynomial 56, [90, 17, 82], ⟨347, true, (11253/40000)⟩⟩, ⟨.polynomial 57, [87, 18, 79], ⟨136, true, (11253/40000)⟩⟩, ⟨.polynomial 25, [6, 77], ⟨15, true, (14523/100000)⟩⟩, ⟨.polynomial 27, [2, 71], ⟨357, true, (4899/31250)⟩⟩, ⟨.polynomial 29, [33], ⟨123, true, (87233/250000)⟩⟩, ⟨.polynomial 31, [5], ⟨135, false, (360153/500000)⟩⟩]
def state31 : List Endpoint := [⟨135, false, (360153/500000)⟩, ⟨123, true, (87233/250000)⟩, ⟨357, true, (4899/31250)⟩, ⟨15, true, (14523/100000)⟩, ⟨136, true, (11253/40000)⟩, ⟨347, true, (11253/40000)⟩, ⟨345, true, (139847/500000)⟩, ⟨248, true, (38373/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨135, false, (360153/500000)⟩, ⟨123, true, (87233/250000)⟩, ⟨357, true, (4899/31250)⟩, ⟨15, true, (14523/100000)⟩, ⟨136, true, (11253/40000)⟩, ⟨347, true, (11253/40000)⟩, ⟨345, true, (139847/500000)⟩, ⟨248, true, (38373/125000)⟩, ⟨245, true, (186667/500000)⟩, ⟨48, true, (317483/1000000)⟩, ⟨34, true, (386387/1000000)⟩, ⟨479, true, (184443/1000000)⟩, ⟨247, true, (120977/1000000)⟩, ⟨46, true, (50721/500000)⟩, ⟨57, true, (55689/500000)⟩, ⟨279, true, (128667/1000000)⟩, ⟨17, true, (153489/1000000)⟩, ⟨37, true, (195409/1000000)⟩, ⟨367, true, (3813/40000)⟩, ⟨359, true, (125601/500000)⟩, ⟨259, true, (221253/1000000)⟩, ⟨59, true, (154447/1000000)⟩, ⟨139, true, (305991/1000000)⟩, ⟨258, true, (451307/1000000)⟩, ⟨256, true, (74313/200000)⟩, ⟨235, true, (6808/15625)⟩, ⟨234, true, (87233/250000)⟩, ⟨69, true, (7631/20000)⟩, ⟨236, true, (40733/250000)⟩, ⟨579, true, (62771/500000)⟩, ⟨27, true, (12969/125000)⟩, ⟨457, true, (159357/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 25, 26, 29, 31, 32, 34, 35, 36, 41, 42, 43, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 2, 14, 17, 68, 22, 51], ⟨179, true, (4807/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [48, 32, 15, 70, 76, 27, 26], ⟨237, true, (186597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [49, 33, 16, 71, 35, 68, 26], ⟨267, true, (35403/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [50, 34, 17, 72, 75, 10, 26], ⟨278, true, (90801/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 66, 70, 32, 34, 21, 73], ⟨67, true, (109247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 67, 71, 33, 6, 44], ⟨136, false, (568763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [50, 68, 72, 34, 14, 12], ⟨456, true, (293/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [51, 69, 73, 35, 27, 26, 62], ⟨569, true, (8383/62500)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (8383/62500)⟩, ⟨456, true, (293/3125)⟩, ⟨136, false, (568763/1000000)⟩, ⟨67, true, (109247/1000000)⟩, ⟨278, true, (90801/500000)⟩, ⟨267, true, (35403/250000)⟩, ⟨237, true, (186597/1000000)⟩, ⟨179, true, (4807/40000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [51, 10, 72, 6, 73, 68], ⟨157, true, (141949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [51, 66, 24, 7, 17, 15, 64], ⟨457, true, (39939/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [52, 67, 25, 8, 34, 69, 2], ⟨567, true, (137751/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [43, 0, 8, 75, 82, 32, 38], ⟨79, true, (154837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [52, 5, 71, 74, 22, 82], ⟨36, true, (38391/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [53, 6, 72, 75, 70, 24, 42], ⟨679, true, (118457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 5, 72, 16, 89, 88, 87], ⟨27, true, (51879/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 65, 33, 73, 34, 66, 7], ⟨579, true, (15699/125000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (15699/125000)⟩, ⟨27, true, (51879/500000)⟩, ⟨679, true, (118457/1000000)⟩, ⟨36, true, (38391/200000)⟩, ⟨79, true, (154837/1000000)⟩, ⟨567, true, (137751/1000000)⟩, ⟨457, true, (39939/250000)⟩, ⟨157, true, (141949/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [53, 65, 69, 70, 42, 14, 83], ⟨236, true, (163241/1000000)⟩⟩, ⟨.polynomial 32, [4, 30, 79], ⟨34, true, (386397/1000000)⟩⟩, ⟨.polynomial 58, [35, 6, 75], ⟨39, true, (221623/500000)⟩⟩, ⟨.polynomial 33, [88, 33, 9], ⟨45, true, (182067/500000)⟩⟩, ⟨.polynomial 35, [36, 15, 70], ⟨16, true, (44467/125000)⟩⟩, ⟨.polynomial 59, [16, 9, 7], ⟨69, true, (382541/1000000)⟩⟩, ⟨.polynomial 36, [5, 88, 84], ⟨234, true, (349241/1000000)⟩⟩, ⟨.polynomial 37, [21, 87, 25], ⟨235, true, (87273/200000)⟩⟩]
def state34 : List Endpoint := [⟨235, true, (87273/200000)⟩, ⟨234, true, (349241/1000000)⟩, ⟨69, true, (382541/1000000)⟩, ⟨16, true, (44467/125000)⟩, ⟨45, true, (182067/500000)⟩, ⟨39, true, (221623/500000)⟩, ⟨34, true, (386397/1000000)⟩, ⟨236, true, (163241/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 38, [36, 88, 14], ⟨245, true, (373733/1000000)⟩⟩, ⟨.polynomial 39, [89, 22, 14], ⟨256, true, (372363/1000000)⟩⟩, ⟨.polynomial 40, [90, 22, 61], ⟨258, true, (225909/500000)⟩⟩, ⟨.polynomial 0, [89, 86, 20], ⟨345, true, (3497/12500)⟩⟩, ⟨.polynomial 41, [86, 85, 27], ⟨139, true, (12247/40000)⟩⟩, ⟨.polynomial 1, [11, 88, 99, 91, 69], ⟨36, true, (191957/1000000)⟩⟩, ⟨.polynomial 63, [5, 92, 96, 2, 74], ⟨456, true, (46913/500000)⟩⟩, ⟨.polynomial 43, [11, 82, 34, 86, 65], ⟨59, true, (77403/500000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (77403/500000)⟩, ⟨456, true, (46913/500000)⟩, ⟨36, true, (191957/1000000)⟩, ⟨139, true, (12247/40000)⟩, ⟨345, true, (3497/12500)⟩, ⟨258, true, (225909/500000)⟩, ⟨256, true, (372363/1000000)⟩, ⟨245, true, (373733/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨59, true, (77403/500000)⟩, ⟨456, true, (46913/500000)⟩, ⟨36, true, (191957/1000000)⟩, ⟨139, true, (12247/40000)⟩, ⟨345, true, (3497/12500)⟩, ⟨258, true, (225909/500000)⟩, ⟨256, true, (372363/1000000)⟩, ⟨245, true, (373733/1000000)⟩, ⟨235, true, (87273/200000)⟩, ⟨234, true, (349241/1000000)⟩, ⟨69, true, (382541/1000000)⟩, ⟨16, true, (44467/125000)⟩, ⟨39, true, (221623/500000)⟩, ⟨34, true, (386397/1000000)⟩, ⟨236, true, (163241/1000000)⟩, ⟨579, true, (15699/125000)⟩, ⟨27, true, (51879/500000)⟩, ⟨457, true, (39939/250000)⟩, ⟨67, true, (109247/1000000)⟩, ⟨278, true, (90801/500000)⟩, ⟨267, true, (35403/250000)⟩, ⟨179, true, (4807/40000)⟩, ⟨135, false, (360153/500000)⟩, ⟨123, true, (87233/250000)⟩, ⟨136, true, (11253/40000)⟩, ⟨347, true, (11253/40000)⟩, ⟨48, true, (317483/1000000)⟩, ⟨46, true, (50721/500000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 22, 27, 28, 29, 31, 32, 33, 36, 37, 41, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [7, 47, 61, 51, 30], ⟨259, true, (110729/500000)⟩⟩, ⟨.polynomial 5, [5, 48, 57, 52, 31], ⟨359, true, (251277/1000000)⟩⟩, ⟨.polynomial 46, [26, 67, 48, 15, 56, 29, 44], ⟨367, true, (95339/1000000)⟩⟩, ⟨.polynomial 8, [16, 63, 28, 73, 68, 11, 40], ⟨37, true, (195517/1000000)⟩⟩, ⟨.polynomial 47, [69, 9, 52, 74, 30, 64, 41], ⟨78, true, (93587/500000)⟩⟩, ⟨.polynomial 48, [16, 65, 51, 75, 23, 66, 33], ⟨17, true, (6143/40000)⟩⟩, ⟨.polynomial 60, [38, 66, 52, 13, 56, 67, 34], ⟨147, true, (18343/125000)⟩⟩, ⟨.polynomial 50, [25, 64, 52, 20, 2, 65, 41], ⟨68, true, (30769/250000)⟩⟩]
def state36 : List Endpoint := [⟨68, true, (30769/250000)⟩, ⟨147, true, (18343/125000)⟩, ⟨17, true, (6143/40000)⟩, ⟨78, true, (93587/500000)⟩, ⟨37, true, (195517/1000000)⟩, ⟨367, true, (95339/1000000)⟩, ⟨359, true, (251277/1000000)⟩, ⟨259, true, (110729/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [28, 65, 53, 17, 27, 66, 42], ⟨268, true, (15151/125000)⟩⟩, ⟨.polynomial 61, [69, 12, 24, 32, 8, 63, 31], ⟨279, true, (128963/1000000)⟩⟩, ⟨.polynomial 62, [80, 63, 70, 22, 26, 8, 48], ⟨57, true, (27883/250000)⟩⟩, ⟨.polynomial 11, [82, 12, 77, 73, 81, 69, 50], ⟨46, true, (101459/1000000)⟩⟩, ⟨.polynomial 52, [82, 60, 17, 77, 80, 29, 53], ⟨247, true, (60537/500000)⟩⟩, ⟨.polynomial 53, [17, 34, 65, 66, 72, 28, 35], ⟨479, true, (184697/1000000)⟩⟩, ⟨.polynomial 15, [16, 2, 72], ⟨34, true, (24151/62500)⟩⟩, ⟨.polynomial 17, [80, 9, 8], ⟨14, true, (393319/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (393319/1000000)⟩, ⟨34, true, (24151/62500)⟩, ⟨479, true, (184697/1000000)⟩, ⟨247, true, (60537/500000)⟩, ⟨46, true, (101459/1000000)⟩, ⟨57, true, (27883/250000)⟩, ⟨279, true, (128963/1000000)⟩, ⟨268, true, (15151/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 18, [4, 8, 65], ⟨48, true, (63507/200000)⟩⟩, ⟨.polynomial 20, [4, 77, 34], ⟨245, true, (37383/100000)⟩⟩, ⟨.polynomial 55, [80, 9, 67], ⟨248, true, (38401/125000)⟩⟩, ⟨.polynomial 64, [77, 74, 20], ⟨345, true, (139913/500000)⟩⟩, ⟨.polynomial 56, [78, 17, 70], ⟨347, true, (281339/1000000)⟩⟩, ⟨.polynomial 57, [75, 18, 67], ⟨136, true, (281339/1000000)⟩⟩, ⟨.polynomial 25, [6, 65], ⟨15, true, (72651/500000)⟩⟩, ⟨.polynomial 27, [2, 59], ⟨357, true, (6271/40000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (6271/40000)⟩, ⟨15, true, (72651/500000)⟩, ⟨136, true, (281339/1000000)⟩, ⟨347, true, (281339/1000000)⟩, ⟨345, true, (139913/500000)⟩, ⟨248, true, (38401/125000)⟩, ⟨245, true, (37383/100000)⟩, ⟨48, true, (63507/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 29, [33], ⟨123, true, (349241/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨135, false, (360087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 2, 15, 22, 90, 29, 73], ⟨179, true, (30059/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [70, 44, 16, 92, 98, 36, 35], ⟨237, true, (37361/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [71, 45, 17, 93, 57, 90, 34], ⟨267, true, (35437/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 46, 18, 94, 97, 10, 34], ⟨278, true, (90883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 88, 92, 44, 46, 26, 95], ⟨67, true, (109263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [71, 89, 93, 45, 6, 66], ⟨136, false, (284359/500000)⟩⟩]
def state39 : List Endpoint := [⟨136, false, (284359/500000)⟩, ⟨67, true, (109263/1000000)⟩, ⟨278, true, (90883/500000)⟩, ⟨267, true, (35437/250000)⟩, ⟨237, true, (37361/200000)⟩, ⟨179, true, (30059/250000)⟩, ⟨135, false, (360087/500000)⟩, ⟨123, true, (349241/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [72, 90, 94, 46, 14, 12], ⟨456, true, (1877/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [73, 91, 95, 47, 32, 31, 84], ⟨569, true, (16771/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [73, 10, 94, 6, 95, 90], ⟨157, true, (141953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [73, 88, 25, 7, 17, 15, 86], ⟨457, true, (159913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [74, 89, 26, 8, 42, 91, 2], ⟨567, true, (8617/62500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [65, 0, 8, 97, 104, 37, 47], ⟨79, true, (1551/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [74, 5, 93, 96, 23, 104], ⟨36, true, (191961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [75, 6, 94, 97, 92, 25, 54], ⟨679, true, (2963/25000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (2963/25000)⟩, ⟨36, true, (191961/1000000)⟩, ⟨79, true, (1551/10000)⟩, ⟨567, true, (8617/62500)⟩, ⟨457, true, (159913/1000000)⟩, ⟨157, true, (141953/1000000)⟩, ⟨569, true, (16771/125000)⟩, ⟨456, true, (1877/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨679, true, (2963/25000)⟩, ⟨36, true, (191961/1000000)⟩, ⟨79, true, (1551/10000)⟩, ⟨567, true, (8617/62500)⟩, ⟨457, true, (159913/1000000)⟩, ⟨157, true, (141953/1000000)⟩, ⟨569, true, (16771/125000)⟩, ⟨456, true, (1877/20000)⟩, ⟨136, false, (284359/500000)⟩, ⟨67, true, (109263/1000000)⟩, ⟨278, true, (90883/500000)⟩, ⟨267, true, (35437/250000)⟩, ⟨237, true, (37361/200000)⟩, ⟨179, true, (30059/250000)⟩, ⟨135, false, (360087/500000)⟩, ⟨123, true, (349241/1000000)⟩, ⟨357, true, (6271/40000)⟩, ⟨15, true, (72651/500000)⟩, ⟨136, true, (281339/1000000)⟩, ⟨347, true, (281339/1000000)⟩, ⟨48, true, (63507/200000)⟩, ⟨247, true, (60537/500000)⟩, ⟨46, true, (101459/1000000)⟩, ⟨57, true, (27883/250000)⟩, ⟨17, true, (6143/40000)⟩, ⟨37, true, (195517/1000000)⟩, ⟨367, true, (95339/1000000)⟩, ⟨359, true, (251277/1000000)⟩, ⟨234, true, (349241/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 27, 28, 29, 34, 36, 37, 38, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 5, 55, 16, 72, 71, 70], ⟨27, true, (103759/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 48, 27, 56, 28, 49, 7], ⟨579, true, (62807/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [36, 48, 52, 53, 30, 14, 66], ⟨236, true, (32669/200000)⟩⟩, ⟨.polynomial 32, [4, 25, 62], ⟨34, true, (19321/50000)⟩⟩, ⟨.polynomial 58, [29, 6, 58], ⟨39, true, (443617/1000000)⟩⟩, ⟨.polynomial 33, [71, 28, 9], ⟨45, true, (72889/200000)⟩⟩, ⟨.polynomial 35, [30, 15, 53], ⟨16, true, (177919/500000)⟩⟩, ⟨.polynomial 59, [16, 9, 7], ⟨69, true, (382883/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (382883/1000000)⟩, ⟨16, true, (177919/500000)⟩, ⟨45, true, (72889/200000)⟩, ⟨39, true, (443617/1000000)⟩, ⟨34, true, (19321/50000)⟩, ⟨236, true, (32669/200000)⟩, ⟨579, true, (62807/500000)⟩, ⟨27, true, (103759/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [5, 71, 67], ⟨234, true, (69869/200000)⟩⟩, ⟨.polynomial 37, [21, 70, 25], ⟨235, true, (21829/50000)⟩⟩, ⟨.polynomial 38, [31, 71, 14], ⟨245, true, (373987/1000000)⟩⟩, ⟨.polynomial 39, [72, 22, 14], ⟨256, true, (18631/50000)⟩⟩, ⟨.polynomial 40, [73, 22, 44], ⟨258, true, (225991/500000)⟩⟩, ⟨.polynomial 0, [72, 69, 20], ⟨345, true, (5597/20000)⟩⟩, ⟨.polynomial 41, [69, 68, 27], ⟨139, true, (76559/250000)⟩⟩, ⟨.polynomial 63, [4, 74, 78, 1, 56], ⟨456, true, (23469/250000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (23469/250000)⟩, ⟨139, true, (76559/250000)⟩, ⟨345, true, (5597/20000)⟩, ⟨258, true, (225991/500000)⟩, ⟨256, true, (18631/50000)⟩, ⟨245, true, (373987/1000000)⟩, ⟨235, true, (21829/50000)⟩, ⟨234, true, (69869/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [10, 64, 33, 68, 47], ⟨59, true, (154923/1000000)⟩⟩, ⟨.polynomial 4, [6, 65, 79, 69, 48], ⟨259, true, (44307/200000)⟩⟩, ⟨.polynomial 5, [4, 66, 75, 70, 49], ⟨359, true, (50261/200000)⟩⟩, ⟨.polynomial 46, [37, 85, 66, 15, 74, 41, 62], ⟨367, true, (47673/500000)⟩⟩, ⟨.polynomial 8, [16, 81, 39, 91, 86, 10, 58], ⟨37, true, (39111/200000)⟩⟩, ⟨.polynomial 47, [87, 8, 70, 92, 41, 82, 59], ⟨78, true, (37441/200000)⟩⟩, ⟨.polynomial 48, [15, 83, 69, 93, 31, 84, 51], ⟨17, true, (76801/500000)⟩⟩, ⟨.polynomial 60, [56, 84, 70, 12, 74, 85, 52], ⟨147, true, (29357/200000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (29357/200000)⟩, ⟨17, true, (76801/500000)⟩, ⟨78, true, (37441/200000)⟩, ⟨37, true, (39111/200000)⟩, ⟨367, true, (47673/500000)⟩, ⟨359, true, (50261/200000)⟩, ⟨259, true, (44307/200000)⟩, ⟨59, true, (154923/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [33, 82, 70, 20, 2, 83, 59], ⟨68, true, (7693/62500)⟩⟩, ⟨.polynomial 51, [36, 83, 71, 16, 35, 84, 60], ⟨268, true, (121281/1000000)⟩⟩, ⟨.polynomial 61, [87, 11, 24, 41, 8, 81, 40], ⟨279, true, (129069/1000000)⟩⟩, ⟨.polynomial 62, [98, 81, 88, 22, 26, 8, 66], ⟨57, true, (111583/1000000)⟩⟩, ⟨.polynomial 11, [100, 12, 95, 91, 99, 87, 68], ⟨46, true, (20293/200000)⟩⟩, ⟨.polynomial 52, [100, 78, 16, 95, 98, 33, 71], ⟨247, true, (30277/250000)⟩⟩, ⟨.polynomial 53, [16, 43, 83, 84, 90, 28, 44], ⟨479, true, (184791/1000000)⟩⟩, ⟨.polynomial 15, [32, 2, 90], ⟨34, true, (193213/500000)⟩⟩]
def state44 : List Endpoint := [⟨34, true, (193213/500000)⟩, ⟨479, true, (184791/1000000)⟩, ⟨247, true, (30277/250000)⟩, ⟨46, true, (20293/200000)⟩, ⟨57, true, (111583/1000000)⟩, ⟨279, true, (129069/1000000)⟩, ⟨268, true, (121281/1000000)⟩, ⟨68, true, (7693/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨34, true, (193213/500000)⟩, ⟨479, true, (184791/1000000)⟩, ⟨247, true, (30277/250000)⟩, ⟨46, true, (20293/200000)⟩, ⟨57, true, (111583/1000000)⟩, ⟨279, true, (129069/1000000)⟩, ⟨268, true, (121281/1000000)⟩, ⟨68, true, (7693/62500)⟩, ⟨147, true, (29357/200000)⟩, ⟨17, true, (76801/500000)⟩, ⟨37, true, (39111/200000)⟩, ⟨367, true, (47673/500000)⟩, ⟨359, true, (50261/200000)⟩, ⟨259, true, (44307/200000)⟩, ⟨59, true, (154923/1000000)⟩, ⟨456, true, (23469/250000)⟩, ⟨139, true, (76559/250000)⟩, ⟨258, true, (225991/500000)⟩, ⟨256, true, (18631/50000)⟩, ⟨235, true, (21829/50000)⟩, ⟨234, true, (69869/200000)⟩, ⟨69, true, (382883/1000000)⟩, ⟨236, true, (32669/200000)⟩, ⟨579, true, (62807/500000)⟩, ⟨27, true, (103759/1000000)⟩, ⟨457, true, (159913/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 29, 30, 31, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 17, [63, 9, 8], ⟨14, true, (393387/1000000)⟩⟩, ⟨.polynomial 18, [4, 8, 48], ⟨48, true, (317553/1000000)⟩⟩, ⟨.polynomial 20, [4, 60, 27], ⟨245, true, (374021/1000000)⟩⟩, ⟨.polynomial 55, [63, 9, 50], ⟨248, true, (307281/1000000)⟩⟩, ⟨.polynomial 64, [60, 57, 19], ⟨345, true, (69969/250000)⟩⟩, ⟨.polynomial 56, [61, 16, 53], ⟨347, true, (140673/500000)⟩⟩, ⟨.polynomial 57, [58, 17, 50], ⟨136, true, (140673/500000)⟩⟩, ⟨.polynomial 25, [6, 48], ⟨15, true, (145327/1000000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (145327/1000000)⟩, ⟨136, true, (140673/500000)⟩, ⟨347, true, (140673/500000)⟩, ⟨345, true, (69969/250000)⟩, ⟨248, true, (307281/1000000)⟩, ⟨245, true, (374021/1000000)⟩, ⟨48, true, (317553/1000000)⟩, ⟨14, true, (393387/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [2, 42], ⟨357, true, (156779/1000000)⟩⟩, ⟨.polynomial 29, [29], ⟨123, true, (69869/200000)⟩⟩, ⟨.polynomial 31, [5], ⟨135, false, (180031/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 2, 15, 21, 73, 27, 56], ⟨179, true, (1879/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [53, 37, 16, 75, 81, 32, 31], ⟨237, true, (299/1600)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [54, 38, 17, 76, 40, 73, 31], ⟨267, true, (70897/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [55, 39, 18, 77, 80, 10, 31], ⟨278, true, (181819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 71, 75, 37, 39, 25, 78], ⟨67, true, (109269/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (109269/1000000)⟩, ⟨278, true, (181819/1000000)⟩, ⟨267, true, (70897/500000)⟩, ⟨237, true, (299/1600)⟩, ⟨179, true, (1879/15625)⟩, ⟨135, false, (180031/250000)⟩, ⟨123, true, (69869/200000)⟩, ⟨357, true, (156779/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [54, 72, 76, 38, 6, 49], ⟨136, false, (568703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [55, 73, 77, 39, 14, 12], ⟨456, true, (23471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [56, 74, 78, 40, 31, 30, 67], ⟨569, true, (134183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [56, 10, 77, 6, 78, 73], ⟨157, true, (70977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [56, 71, 25, 7, 17, 15, 69], ⟨457, true, (39993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [57, 72, 26, 8, 39, 74, 2], ⟨567, true, (137911/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [48, 0, 8, 80, 87, 36, 43], ⟨79, true, (155189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [57, 5, 76, 79, 23, 87], ⟨36, true, (191963/1000000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (191963/1000000)⟩, ⟨79, true, (155189/1000000)⟩, ⟨567, true, (137911/1000000)⟩, ⟨457, true, (39993/250000)⟩, ⟨157, true, (70977/500000)⟩, ⟨569, true, (134183/1000000)⟩, ⟨456, true, (23471/250000)⟩, ⟨136, false, (568703/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [58, 6, 77, 80, 75, 25, 47], ⟨679, true, (118543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 5, 77, 16, 94, 93, 92], ⟨27, true, (1297/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 70, 37, 78, 38, 71, 7], ⟨579, true, (62811/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [58, 70, 74, 75, 47, 14, 88], ⟨236, true, (8169/50000)⟩⟩, ⟨.polynomial 32, [4, 31, 84], ⟨34, true, (96607/250000)⟩⟩, ⟨.polynomial 58, [39, 6, 80], ⟨39, true, (13867/31250)⟩⟩, ⟨.polynomial 33, [93, 34, 9], ⟨45, true, (72911/200000)⟩⟩, ⟨.polynomial 35, [40, 15, 75], ⟨16, true, (355871/1000000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (355871/1000000)⟩, ⟨45, true, (72911/200000)⟩, ⟨39, true, (13867/31250)⟩, ⟨34, true, (96607/250000)⟩, ⟨236, true, (8169/50000)⟩, ⟨579, true, (62811/500000)⟩, ⟨27, true, (1297/12500)⟩, ⟨679, true, (118543/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [16, 9, 7], ⟨69, true, (383001/1000000)⟩⟩, ⟨.polynomial 36, [5, 93, 89], ⟨234, true, (17469/50000)⟩⟩, ⟨.polynomial 37, [21, 92, 25], ⟨235, true, (218327/500000)⟩⟩, ⟨.polynomial 38, [37, 93, 14], ⟨245, true, (1169/3125)⟩⟩, ⟨.polynomial 39, [94, 22, 14], ⟨256, true, (74541/200000)⟩⟩, ⟨.polynomial 40, [95, 22, 66], ⟨258, true, (90407/200000)⟩⟩, ⟨.polynomial 0, [94, 91, 20], ⟨345, true, (69971/250000)⟩⟩, ⟨.polynomial 41, [91, 90, 27], ⟨139, true, (19141/62500)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (19141/62500)⟩, ⟨345, true, (69971/250000)⟩, ⟨258, true, (90407/200000)⟩, ⟨256, true, (74541/200000)⟩, ⟨245, true, (1169/3125)⟩, ⟨235, true, (218327/500000)⟩, ⟨234, true, (17469/50000)⟩, ⟨69, true, (383001/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨139, true, (19141/62500)⟩, ⟨345, true, (69971/250000)⟩, ⟨258, true, (90407/200000)⟩, ⟨256, true, (74541/200000)⟩, ⟨245, true, (1169/3125)⟩, ⟨235, true, (218327/500000)⟩, ⟨234, true, (17469/50000)⟩, ⟨69, true, (383001/1000000)⟩, ⟨16, true, (355871/1000000)⟩, ⟨45, true, (72911/200000)⟩, ⟨39, true, (13867/31250)⟩, ⟨34, true, (96607/250000)⟩, ⟨236, true, (8169/50000)⟩, ⟨579, true, (62811/500000)⟩, ⟨27, true, (1297/12500)⟩, ⟨36, true, (191963/1000000)⟩, ⟨457, true, (39993/250000)⟩, ⟨67, true, (109269/1000000)⟩, ⟨278, true, (181819/1000000)⟩, ⟨267, true, (70897/500000)⟩, ⟨179, true, (1879/15625)⟩, ⟨135, false, (180031/250000)⟩, ⟨123, true, (69869/200000)⟩, ⟨15, true, (145327/1000000)⟩, ⟨136, true, (140673/500000)⟩, ⟨347, true, (140673/500000)⟩, ⟨48, true, (317553/1000000)⟩, ⟨46, true, (20293/200000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨146, true, (178117/1000000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨35, false, (436476364197/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (32950801/250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 24, 25, 26, 28, 29, 30, 32, 33, 34, 38, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [4, 58, 62, 1, 40], ⟨456, true, (46947/500000)⟩⟩, ⟨.polynomial 43, [10, 48, 24, 52, 31], ⟨59, true, (38741/250000)⟩⟩, ⟨.polynomial 4, [6, 49, 63, 53, 32], ⟨259, true, (221563/1000000)⟩⟩, ⟨.polynomial 5, [4, 50, 59, 54, 33], ⟨359, true, (50263/200000)⟩⟩, ⟨.polynomial 46, [28, 69, 50, 15, 58, 31, 46], ⟨367, true, (95349/1000000)⟩⟩, ⟨.polynomial 8, [16, 65, 30, 75, 70, 10, 42], ⟨37, true, (195569/1000000)⟩⟩, ⟨.polynomial 47, [71, 8, 54, 76, 32, 66, 43], ⟨78, true, (37443/200000)⟩⟩, ⟨.polynomial 48, [15, 67, 53, 77, 24, 68, 35], ⟨17, true, (153611/1000000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (153611/1000000)⟩, ⟨78, true, (37443/200000)⟩, ⟨37, true, (195569/1000000)⟩, ⟨367, true, (95349/1000000)⟩, ⟨359, true, (50263/200000)⟩, ⟨259, true, (221563/1000000)⟩, ⟨59, true, (38741/250000)⟩, ⟨456, true, (46947/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [40, 68, 54, 12, 58, 69, 36], ⟨147, true, (367/2500)⟩⟩, ⟨.polynomial 50, [26, 66, 54, 20, 2, 67, 43], ⟨68, true, (123093/1000000)⟩⟩, ⟨.polynomial 51, [29, 67, 55, 16, 28, 68, 44], ⟨268, true, (24261/200000)⟩⟩, ⟨.polynomial 61, [71, 11, 24, 33, 8, 65, 32], ⟨279, true, (64553/500000)⟩⟩, ⟨.polynomial 62, [82, 65, 72, 22, 26, 8, 50], ⟨57, true, (279/2500)⟩⟩, ⟨.polynomial 11, [84, 12, 79, 75, 83, 71, 52], ⟨46, true, (101467/1000000)⟩⟩, ⟨.polynomial 52, [84, 62, 16, 79, 82, 30, 55], ⟨247, true, (757/6250)⟩⟩, ⟨.polynomial 53, [16, 35, 67, 68, 74, 28, 36], ⟨479, true, (7393/40000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (7393/40000)⟩, ⟨247, true, (757/6250)⟩, ⟨46, true, (101467/1000000)⟩, ⟨57, true, (279/2500)⟩, ⟨279, true, (64553/500000)⟩, ⟨268, true, (24261/200000)⟩, ⟨68, true, (123093/1000000)⟩, ⟨147, true, (367/2500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 15, [31, 2, 74], ⟨34, true, (38643/100000)⟩⟩, ⟨.polynomial 17, [82, 9, 8], ⟨14, true, (393411/1000000)⟩⟩, ⟨.polynomial 18, [4, 8, 67], ⟨48, true, (7939/25000)⟩⟩, ⟨.polynomial 20, [4, 79, 35], ⟨245, true, (93523/250000)⟩⟩, ⟨.polynomial 55, [82, 9, 69], ⟨248, true, (61461/200000)⟩⟩, ⟨.polynomial 64, [79, 76, 20], ⟨345, true, (139947/500000)⟩⟩, ⟨.polynomial 56, [80, 17, 72], ⟨347, true, (281349/1000000)⟩⟩, ⟨.polynomial 57, [77, 18, 69], ⟨136, true, (281349/1000000)⟩⟩]
def state52 : List Endpoint := [⟨136, true, (281349/1000000)⟩, ⟨347, true, (281349/1000000)⟩, ⟨345, true, (139947/500000)⟩, ⟨248, true, (61461/200000)⟩, ⟨245, true, (93523/250000)⟩, ⟨48, true, (7939/25000)⟩, ⟨14, true, (393411/1000000)⟩, ⟨34, true, (38643/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 25, [6, 67], ⟨15, true, (18167/125000)⟩⟩, ⟨.polynomial 27, [2, 61], ⟨357, true, (156781/1000000)⟩⟩, ⟨.polynomial 29, [32], ⟨123, true, (17469/50000)⟩⟩, ⟨.polynomial 31, [5], ⟨135, false, (360053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 2, 15, 22, 92, 28, 75], ⟨179, true, (120263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [72, 45, 16, 94, 100, 35, 34], ⟨237, true, (93449/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [73, 46, 17, 95, 59, 92, 33], ⟨267, true, (141809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [74, 47, 18, 96, 99, 10, 33], ⟨278, true, (181837/1000000)⟩⟩]
def state53 : List Endpoint := [⟨278, true, (181837/1000000)⟩, ⟨267, true, (141809/1000000)⟩, ⟨237, true, (93449/500000)⟩, ⟨179, true, (120263/1000000)⟩, ⟨135, false, (360053/500000)⟩, ⟨123, true, (17469/50000)⟩, ⟨357, true, (156781/1000000)⟩, ⟨15, true, (18167/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨278, true, (181837/1000000)⟩, ⟨267, true, (141809/1000000)⟩, ⟨237, true, (93449/500000)⟩, ⟨179, true, (120263/1000000)⟩, ⟨135, false, (360053/500000)⟩, ⟨123, true, (17469/50000)⟩, ⟨357, true, (156781/1000000)⟩, ⟨15, true, (18167/125000)⟩, ⟨136, true, (281349/1000000)⟩, ⟨347, true, (281349/1000000)⟩, ⟨345, true, (139947/500000)⟩, ⟨245, true, (93523/250000)⟩, ⟨48, true, (7939/25000)⟩, ⟨34, true, (38643/100000)⟩, ⟨479, true, (7393/40000)⟩, ⟨247, true, (757/6250)⟩, ⟨46, true, (101467/1000000)⟩, ⟨57, true, (279/2500)⟩, ⟨279, true, (64553/500000)⟩, ⟨17, true, (153611/1000000)⟩, ⟨37, true, (195569/1000000)⟩, ⟨367, true, (95349/1000000)⟩, ⟨359, true, (50263/200000)⟩, ⟨259, true, (221563/1000000)⟩, ⟨59, true, (38741/250000)⟩, ⟨256, true, (74541/200000)⟩, ⟨234, true, (17469/50000)⟩, ⟨69, true, (383001/1000000)⟩, ⟨236, true, (8169/50000)⟩, ⟨579, true, (62811/500000)⟩, ⟨27, true, (1297/12500)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨134, false, (434078213/500000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨14, false, (375143/500000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 35, 38, 39, 44, 45, 46, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 58, 62, 28, 30, 20, 64], ⟨67, true, (109271/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 59, 63, 29, 6, 38], ⟨136, false, (284349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [44, 60, 64, 30, 13, 12], ⟨456, true, (93897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [45, 61, 65, 31, 26, 25, 55], ⟨569, true, (134189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [45, 10, 64, 6, 65, 60], ⟨157, true, (28391/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [45, 58, 23, 7, 16, 15, 57], ⟨457, true, (159993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [46, 59, 24, 8, 31, 61, 2], ⟨567, true, (34481/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [38, 0, 8, 67, 73, 31, 34], ⟨79, true, (7761/50000)⟩⟩]
def state54 : List Endpoint := [⟨79, true, (7761/50000)⟩, ⟨567, true, (34481/250000)⟩, ⟨457, true, (159993/1000000)⟩, ⟨157, true, (28391/200000)⟩, ⟨569, true, (134189/1000000)⟩, ⟨456, true, (93897/1000000)⟩, ⟨136, false, (284349/500000)⟩, ⟨67, true, (109271/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [46, 5, 63, 66, 21, 73], ⟨36, true, (47991/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [47, 6, 64, 67, 62, 23, 38], ⟨679, true, (14819/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 5, 64, 16, 80, 79, 78], ⟨27, true, (103761/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 58, 32, 65, 33, 59, 7], ⟨579, true, (201/1600)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [47, 58, 62, 63, 38, 14, 75], ⟨236, true, (2553/15625)⟩⟩, ⟨.polynomial 32, [4, 29, 71], ⟨34, true, (386431/1000000)⟩⟩, ⟨.polynomial 58, [34, 6, 67], ⟨39, true, (443789/1000000)⟩⟩, ⟨.polynomial 33, [79, 32, 9], ⟨45, true, (364593/1000000)⟩⟩]
def state55 : List Endpoint := [⟨45, true, (364593/1000000)⟩, ⟨39, true, (443789/1000000)⟩, ⟨34, true, (386431/1000000)⟩, ⟨236, true, (2553/15625)⟩, ⟨579, true, (201/1600)⟩, ⟨27, true, (103761/1000000)⟩, ⟨679, true, (14819/125000)⟩, ⟨36, true, (47991/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 35, [35, 15, 63], ⟨16, true, (177941/500000)⟩⟩, ⟨.polynomial 59, [16, 9, 7], ⟨69, true, (383043/1000000)⟩⟩, ⟨.polynomial 36, [5, 80, 76], ⟨234, true, (21837/62500)⟩⟩, ⟨.polynomial 37, [21, 79, 25], ⟨235, true, (436679/1000000)⟩⟩, ⟨.polynomial 38, [35, 80, 14], ⟨245, true, (374113/1000000)⟩⟩, ⟨.polynomial 39, [81, 22, 14], ⟨256, true, (372733/1000000)⟩⟩, ⟨.polynomial 40, [82, 22, 56], ⟨258, true, (452053/1000000)⟩⟩, ⟨.polynomial 0, [81, 78, 20], ⟨345, true, (279897/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (279897/1000000)⟩, ⟨258, true, (452053/1000000)⟩, ⟨256, true, (372733/1000000)⟩, ⟨245, true, (374113/1000000)⟩, ⟨235, true, (436679/1000000)⟩, ⟨234, true, (21837/62500)⟩, ⟨69, true, (383043/1000000)⟩, ⟨16, true, (177941/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [78, 77, 27], ⟨139, true, (306263/1000000)⟩⟩, ⟨.polynomial 63, [4, 83, 87, 1, 67], ⟨456, true, (93901/1000000)⟩⟩, ⟨.polynomial 43, [10, 74, 33, 78, 59], ⟨59, true, (77489/500000)⟩⟩, ⟨.polynomial 4, [6, 75, 88, 79, 60], ⟨259, true, (221573/1000000)⟩⟩, ⟨.polynomial 5, [4, 76, 84, 80, 61], ⟨359, true, (251319/1000000)⟩⟩, ⟨.polynomial 46, [37, 93, 76, 15, 83, 45, 73], ⟨367, true, (1907/20000)⟩⟩, ⟨.polynomial 8, [16, 90, 39, 99, 94, 10, 69], ⟨37, true, (195573/1000000)⟩⟩, ⟨.polynomial 47, [95, 8, 80, 100, 43, 91, 70], ⟨78, true, (187219/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (187219/1000000)⟩, ⟨37, true, (195573/1000000)⟩, ⟨367, true, (1907/20000)⟩, ⟨359, true, (251319/1000000)⟩, ⟨259, true, (221573/1000000)⟩, ⟨59, true, (77489/500000)⟩, ⟨456, true, (93901/1000000)⟩, ⟨139, true, (306263/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨78, true, (187219/1000000)⟩, ⟨37, true, (195573/1000000)⟩, ⟨367, true, (1907/20000)⟩, ⟨359, true, (251319/1000000)⟩, ⟨259, true, (221573/1000000)⟩, ⟨59, true, (77489/500000)⟩, ⟨456, true, (93901/1000000)⟩, ⟨139, true, (306263/1000000)⟩, ⟨258, true, (452053/1000000)⟩, ⟨256, true, (372733/1000000)⟩, ⟨235, true, (436679/1000000)⟩, ⟨234, true, (21837/62500)⟩, ⟨69, true, (383043/1000000)⟩, ⟨16, true, (177941/500000)⟩, ⟨39, true, (443789/1000000)⟩, ⟨34, true, (386431/1000000)⟩, ⟨236, true, (2553/15625)⟩, ⟨579, true, (201/1600)⟩, ⟨27, true, (103761/1000000)⟩, ⟨36, true, (47991/250000)⟩, ⟨457, true, (159993/1000000)⟩, ⟨67, true, (109271/1000000)⟩, ⟨278, true, (181837/1000000)⟩, ⟨267, true, (141809/1000000)⟩, ⟨135, false, (360053/500000)⟩, ⟨123, true, (17469/50000)⟩, ⟨256, false, (287341/500000)⟩, ⟨26, true, (63607/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨345, false, (45293397703/100000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨235, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨58, false, (876077/1000000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (54848430181/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 31, 32, 33, 36, 37, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [13, 53, 40, 61, 21, 54, 26], ⟨17, true, (76807/500000)⟩⟩, ⟨.polynomial 50, [22, 51, 40, 16, 1, 52, 32], ⟨68, true, (61547/500000)⟩⟩, ⟨.polynomial 51, [25, 52, 41, 13, 24, 53, 33], ⟨268, true, (121313/1000000)⟩⟩, ⟨.polynomial 61, [56, 10, 20, 28, 7, 50, 27], ⟨279, true, (129119/1000000)⟩⟩, ⟨.polynomial 62, [65, 50, 57, 18, 22, 7, 38], ⟨57, true, (111607/1000000)⟩⟩, ⟨.polynomial 11, [67, 11, 63, 60, 66, 56, 40], ⟨46, true, (25367/250000)⟩⟩, ⟨.polynomial 52, [67, 48, 14, 63, 66, 26, 43], ⟨247, true, (30281/250000)⟩⟩, ⟨.polynomial 15, [26, 1, 58], ⟨34, true, (6038/15625)⟩⟩]
def state58 : List Endpoint := [⟨34, true, (6038/15625)⟩, ⟨247, true, (30281/250000)⟩, ⟨46, true, (25367/250000)⟩, ⟨57, true, (111607/1000000)⟩, ⟨279, true, (129119/1000000)⟩, ⟨268, true, (121313/1000000)⟩, ⟨68, true, (61547/500000)⟩, ⟨17, true, (76807/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [2, 6, 51], ⟨48, true, (158781/500000)⟩⟩, ⟨.polynomial 20, [2, 62, 29], ⟨245, true, (374117/1000000)⟩⟩, ⟨.polynomial 55, [65, 7, 53], ⟨248, true, (307313/1000000)⟩⟩, ⟨.polynomial 64, [62, 59, 17], ⟨345, true, (279901/1000000)⟩⟩, ⟨.polynomial 56, [63, 14, 56], ⟨347, true, (5627/20000)⟩⟩, ⟨.polynomial 27, [0, 45], ⟨357, true, (78391/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [52, 34, 9, 71, 76, 25, 24], ⟨237, true, (186907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [53, 35, 10, 72, 42, 70, 24], ⟨267, true, (70907/500000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (70907/500000)⟩, ⟨237, true, (186907/1000000)⟩, ⟨357, true, (78391/500000)⟩, ⟨347, true, (5627/20000)⟩, ⟨345, true, (279901/1000000)⟩, ⟨248, true, (307313/1000000)⟩, ⟨245, true, (374117/1000000)⟩, ⟨48, true, (158781/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [54, 36, 11, 73, 76, 5, 24], ⟨278, true, (181843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 68, 72, 33, 35, 18, 74], ⟨67, true, (13659/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [54, 69, 73, 34, 8, 6], ⟨456, true, (46951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 70, 74, 35, 23, 22, 64], ⟨569, true, (134191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [54, 66, 16, 5, 10, 8, 65], ⟨457, true, (160001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [55, 67, 17, 6, 30, 69, 1], ⟨567, true, (137929/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [48, 0, 6, 75, 81, 27, 34], ⟨79, true, (155231/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [53, 62, 66, 67, 34, 8, 79], ⟨236, true, (40849/250000)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (40849/250000)⟩, ⟨79, true, (155231/1000000)⟩, ⟨567, true, (137929/1000000)⟩, ⟨457, true, (160001/1000000)⟩, ⟨569, true, (134191/1000000)⟩, ⟨456, true, (46951/500000)⟩, ⟨67, true, (13659/125000)⟩, ⟨278, true, (181843/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨236, true, (40849/250000)⟩, ⟨79, true, (155231/1000000)⟩, ⟨457, true, (160001/1000000)⟩, ⟨456, true, (46951/500000)⟩, ⟨67, true, (13659/125000)⟩, ⟨278, true, (181843/1000000)⟩, ⟨237, true, (186907/1000000)⟩, ⟨357, true, (78391/500000)⟩, ⟨48, true, (158781/500000)⟩, ⟨34, true, (6038/15625)⟩, ⟨247, true, (30281/250000)⟩, ⟨17, true, (76807/500000)⟩, ⟨37, true, (195573/1000000)⟩, ⟨27, true, (103761/1000000)⟩, ⟨256, false, (287341/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (2769/15625)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨347, false, (515957348359/1000000000000)⟩, ⟨245, false, (40316468427/62500000000)⟩, ⟨239, false, (750379/1000000)⟩, ⟨234, false, (647733906211/1000000000000)⟩, ⟨45, false, (161269161119/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (54702565297/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22183531573/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨25, true, (44080836719/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 3, 5, 6, 7, 9, 10, 15, 16, 17, 23, 25, 42, 50, 52, 53, 54, 55, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 85, 86] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [12, 1, 30], ⟨39, true, (110951/250000)⟩⟩, ⟨.polynomial 35, [12, 5, 25], ⟨16, true, (177943/500000)⟩⟩, ⟨.polynomial 36, [2, 40, 36], ⟨234, true, (87349/250000)⟩⟩, ⟨.polynomial 37, [9, 39, 10], ⟨235, true, (436689/1000000)⟩⟩, ⟨.polynomial 38, [14, 40, 6], ⟨245, true, (2993/8000)⟩⟩, ⟨.polynomial 40, [41, 10, 21], ⟨258, true, (452059/1000000)⟩⟩, ⟨.polynomial 0, [40, 37, 9], ⟨345, true, (139951/500000)⟩⟩, ⟨.polynomial 63, [2, 41, 45, 0, 28], ⟨456, true, (93903/1000000)⟩⟩]
def state61 : List Endpoint := [⟨456, true, (93903/1000000)⟩, ⟨345, true, (139951/500000)⟩, ⟨258, true, (452059/1000000)⟩, ⟨245, true, (2993/8000)⟩, ⟨235, true, (436689/1000000)⟩, ⟨234, true, (87349/250000)⟩, ⟨16, true, (177943/500000)⟩, ⟨39, true, (110951/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 5, [1, 33, 40, 37, 23], ⟨359, true, (251321/1000000)⟩⟩, ⟨.polynomial 47, [49, 3, 35, 50, 17, 45, 28], ⟨78, true, (9361/50000)⟩⟩, ⟨.polynomial 48, [8, 46, 34, 51, 14, 47, 24], ⟨17, true, (30723/200000)⟩⟩, ⟨.polynomial 50, [15, 44, 34, 20, 1, 45, 29], ⟨68, true, (24619/200000)⟩⟩, ⟨.polynomial 62, [53, 42, 48, 11, 25, 3, 32], ⟨57, true, (111609/1000000)⟩⟩, ⟨.polynomial 65, [2, 17, 37], ⟨16, true, (355887/1000000)⟩⟩, ⟨.polynomial 64, [48, 45, 6], ⟨345, true, (279903/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [37, 17, 2, 55, 57, 12, 11], ⟨237, true, (18691/100000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (18691/100000)⟩, ⟨345, true, (279903/1000000)⟩, ⟨16, true, (355887/1000000)⟩, ⟨57, true, (111609/1000000)⟩, ⟨68, true, (24619/200000)⟩, ⟨17, true, (30723/200000)⟩, ⟨78, true, (9361/50000)⟩, ⟨359, true, (251321/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨237, true, (18691/100000)⟩, ⟨345, true, (279903/1000000)⟩, ⟨16, true, (355887/1000000)⟩, ⟨68, true, (24619/200000)⟩, ⟨235, true, (436689/1000000)⟩, ⟨234, true, (87349/250000)⟩, ⟨478, false, (231388755497/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 12, 13, 33, 39, 40, 41, 42, 43, 44, 47, 49, 51, 52, 54, 55, 56, 58] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [6, 7, 11, 12, 5, 0, 18], ⟨236, true, (163397/1000000)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (163397/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-436689/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((720097/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-163397/1000000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-355887/1000000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-24619/200000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (436689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((436689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨345, true, (279903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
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
  · have he := hb (⟨236, true, (163397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((163397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (355887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((355887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨68, true, (24619/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((24619/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62233/500000),(57893/125000)), ((124501/1000000),(17423/40000)), ((140283/250000),(13619/15625)), ((555057/1000000),(847851/1000000)), ((555057/1000000),(847851/1000000)), ((555057/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((183747/250000),1), ((62233/500000),(9977/25000)), ((124501/1000000),(31657/55000)), ((145903/200000),1)]

def box0 : Box := [((123937/1000000),(476757/1000000)), ((7747/62500),(218821/500000)), ((560641/1000000),(874201/1000000)), ((22111/40000),(863209/1000000)), ((136641/250000),(26637/31250)), ((136641/250000),(874209/1000000)), ((640311/1000000),(874359/1000000)), ((104963/500000),(633911/1000000)), ((374021/1000000),(155769/250000)), ((372581/1000000),(669101/1000000)), ((36573/50000),1), ((123937/1000000),(422127/1000000)), ((7747/62500),(31657/55000)), ((28743/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(123937/1000000)⟩, ⟨1,11,true,(123937/1000000)⟩, ⟨2,1,false,(218821/500000)⟩, ⟨2,2,true,(560641/1000000)⟩, ⟨3,2,false,(874201/1000000)⟩, ⟨3,10,true,(36573/50000)⟩, ⟨4,4,false,(26637/31250)⟩, ⟨5,3,true,(22111/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123937/1000000),(46523/100000)), ((7747/62500),(218821/500000)), ((560641/1000000),(874201/1000000)), ((22111/40000),(863209/1000000)), ((136641/250000),(26637/31250)), ((136641/250000),(872329/1000000)), ((640311/1000000),(874201/1000000)), ((21779/100000),(633911/1000000)), ((374021/1000000),(311301/500000)), ((372581/1000000),(663941/1000000)), ((36573/50000),1), ((123937/1000000),(104377/250000)), ((7747/62500),(31657/55000)), ((721607/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(872329/1000000)⟩, ⟨6,13,true,(721607/1000000)⟩, ⟨7,7,true,(21779/100000)⟩, ⟨8,6,false,(874201/1000000)⟩, ⟨9,0,false,(46523/100000)⟩, ⟨10,8,false,(311301/500000)⟩, ⟨10,11,false,(104377/250000)⟩, ⟨11,9,false,(663941/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61979/500000),(46523/100000)), ((7747/62500),(218821/500000)), ((560641/1000000),(874201/1000000)), ((22111/40000),(863209/1000000)), ((136641/250000),(26637/31250)), ((22111/40000),(872329/1000000)), ((80591/125000),(874201/1000000)), ((225621/1000000),(79137/125000)), ((11763/31250),(311301/500000)), ((377331/1000000),(663941/1000000)), ((36573/50000),1), ((61979/500000),(104377/250000)), ((7747/62500),(31657/55000)), ((721607/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(225621/1000000)⟩, ⟨13,9,true,(377331/1000000)⟩, ⟨14,7,false,(79137/125000)⟩, ⟨15,8,true,(11763/31250)⟩, ⟨16,6,true,(80591/125000)⟩, ⟨17,5,true,(22111/40000)⟩, ⟨18,0,true,(61979/500000)⟩, ⟨19,11,true,(61979/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124011/1000000),(46523/100000)), ((124269/1000000),(54689/125000)), ((280479/500000),(874201/1000000)), ((22111/40000),(26637/31250)), ((22111/40000),(26637/31250)), ((22111/40000),(872329/1000000)), ((80591/125000),(874201/1000000)), ((225621/1000000),(79137/125000)), ((11763/31250),(311301/500000)), ((377331/1000000),(663941/1000000)), ((36573/50000),1), ((124011/1000000),(104377/250000)), ((124269/1000000),(31657/55000)), ((721607/1000000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(124269/1000000)⟩, ⟨21,1,true,(124269/1000000)⟩, ⟨22,3,false,(26637/31250)⟩, ⟨22,4,true,(22111/40000)⟩, ⟨0,0,true,(124011/1000000)⟩, ⟨1,11,true,(124011/1000000)⟩, ⟨2,1,false,(54689/125000)⟩, ⟨2,2,true,(280479/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124011/1000000),(57959/125000)), ((124269/1000000),(54689/125000)), ((280479/500000),(872319/1000000)), ((138607/250000),(26637/31250)), ((22111/40000),(16977/20000)), ((22111/40000),(17433/20000)), ((80591/125000),(872319/1000000)), ((225621/1000000),(79137/125000)), ((11763/31250),(311301/500000)), ((377331/1000000),(663941/1000000)), ((366969/500000),1), ((124011/1000000),(104377/250000)), ((124269/1000000),(31657/55000)), ((727807/1000000),1)]
def cutGroup4 : List Cut := [⟨3,2,false,(872319/1000000)⟩, ⟨3,10,true,(366969/500000)⟩, ⟨4,4,false,(16977/20000)⟩, ⟨5,3,true,(138607/250000)⟩, ⟨6,5,false,(17433/20000)⟩, ⟨6,13,true,(727807/1000000)⟩, ⟨8,6,false,(872319/1000000)⟩, ⟨9,0,false,(57959/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124011/1000000),(57959/125000)), ((124269/1000000),(54689/125000)), ((280479/500000),(872319/1000000)), ((138607/250000),(26637/31250)), ((22111/40000),(16977/20000)), ((22111/40000),(17433/20000)), ((162217/250000),(872319/1000000)), ((227687/1000000),(62191/100000)), ((379683/1000000),(123391/200000)), ((189513/500000),(662099/1000000)), ((366969/500000),1), ((124011/1000000),(404971/1000000)), ((124269/1000000),(31657/55000)), ((727807/1000000),1)]
def cutGroup5 : List Cut := [⟨10,8,false,(123391/200000)⟩, ⟨10,11,false,(404971/1000000)⟩, ⟨11,9,false,(662099/1000000)⟩, ⟨12,7,true,(227687/1000000)⟩, ⟨13,9,true,(189513/500000)⟩, ⟨14,7,false,(62191/100000)⟩, ⟨15,8,true,(379683/1000000)⟩, ⟨16,6,true,(162217/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124323/1000000),(57959/125000)), ((124443/1000000),(54689/125000)), ((280479/500000),(109033/125000)), ((138607/250000),(16977/20000)), ((138607/250000),(16977/20000)), ((138607/250000),(17433/20000)), ((162217/250000),(872319/1000000)), ((227687/1000000),(62191/100000)), ((379683/1000000),(123391/200000)), ((189513/500000),(662099/1000000)), ((366969/500000),1), ((124323/1000000),(404971/1000000)), ((124443/1000000),(31657/55000)), ((727807/1000000),1)]
def cutGroup6 : List Cut := [⟨17,5,true,(138607/250000)⟩, ⟨18,0,true,(124323/1000000)⟩, ⟨19,11,true,(124323/1000000)⟩, ⟨23,2,false,(109033/125000)⟩, ⟨20,12,true,(124443/1000000)⟩, ⟨21,1,true,(124443/1000000)⟩, ⟨22,3,false,(16977/20000)⟩, ⟨22,4,true,(138607/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124361/1000000),(57959/125000)), ((124443/1000000),(17423/40000)), ((140283/250000),(435817/500000)), ((555057/1000000),(16977/20000)), ((138607/250000),(847851/1000000)), ((138607/250000),(17433/20000)), ((162217/250000),(872319/1000000)), ((227687/1000000),(62191/100000)), ((379683/1000000),(123391/200000)), ((189513/500000),(662099/1000000)), ((183747/250000),1), ((124361/1000000),(404971/1000000)), ((124443/1000000),(31657/55000)), ((727807/1000000),1)]
def cutGroup7 : List Cut := [⟨0,0,true,(124361/1000000)⟩, ⟨1,11,true,(124361/1000000)⟩, ⟨2,1,false,(17423/40000)⟩, ⟨2,2,true,(140283/250000)⟩, ⟨3,2,false,(435817/500000)⟩, ⟨3,10,true,(183747/250000)⟩, ⟨4,4,false,(847851/1000000)⟩, ⟨5,3,true,(555057/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124361/1000000),(57893/125000)), ((124443/1000000),(17423/40000)), ((140283/250000),(435817/500000)), ((555057/1000000),(16977/20000)), ((138607/250000),(847851/1000000)), ((138607/250000),(435721/500000)), ((162217/250000),(435817/500000)), ((114427/500000),(62191/100000)), ((379683/1000000),(614901/1000000)), ((189513/500000),(13121/20000)), ((183747/250000),1), ((124361/1000000),(9977/25000)), ((124443/1000000),(31657/55000)), ((145903/200000),1)]
def cutGroup8 : List Cut := [⟨6,5,false,(435721/500000)⟩, ⟨6,13,true,(145903/200000)⟩, ⟨8,6,false,(435817/500000)⟩, ⟨9,0,false,(57893/125000)⟩, ⟨10,8,false,(614901/1000000)⟩, ⟨10,11,false,(9977/25000)⟩, ⟨11,9,false,(13121/20000)⟩, ⟨12,7,true,(114427/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62233/500000),(57893/125000)), ((124443/1000000),(17423/40000)), ((140283/250000),(13619/15625)), ((555057/1000000),(16977/20000)), ((138607/250000),(847851/1000000)), ((555057/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((183747/250000),1), ((62233/500000),(9977/25000)), ((124443/1000000),(31657/55000)), ((145903/200000),1)]
def cutGroup9 : List Cut := [⟨13,9,true,(47611/125000)⟩, ⟨14,7,false,(309091/500000)⟩, ⟨15,8,true,(381219/1000000)⟩, ⟨16,6,true,(649987/1000000)⟩, ⟨17,5,true,(555057/1000000)⟩, ⟨18,0,true,(62233/500000)⟩, ⟨19,11,true,(62233/500000)⟩, ⟨23,2,false,(13619/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,12,true,(124501/1000000)⟩, ⟨21,1,true,(124501/1000000)⟩, ⟨22,3,false,(847851/1000000)⟩, ⟨22,4,true,(555057/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmmmm
