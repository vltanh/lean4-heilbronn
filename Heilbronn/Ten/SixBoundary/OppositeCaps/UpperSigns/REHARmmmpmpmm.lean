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

/-! The scalar contradiction of the RE/HA route Rmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmpmm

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb12 := (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨458, false, (9702409/25100000)⟩, ⟨145, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨136, false, (5083733618019269/7875125000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6582772851/7875125000)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨249, true, (175334653/787512500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,6) false (5083733618019269/7875125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((5083733618019269/7875125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,1,9) false (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((141208199/251000000))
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
    cap_seed hs (0,3,6) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1778931/3137500))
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
    cap_seed hs (0,2,9) true (725976797851/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((725976797851/1375000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (175334653/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-175334653/787512500))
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
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(-1,[12, 136]), (1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,5,9,1,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 2 4 7 9
def clause : Clause := [[(1,[247, 139]), (-1,[479, 123]), (-1,[279, 134]), (-1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(1,[39, 579]), (-1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 2 3 4 5
def clause : Clause := [[(-1,[234, 57]), (-1,[345, 27]), (1,[245, 37]), (-1,[235, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(1,[357, 249]), (-1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 37, 34], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [64, 48, 62, 51, 22], ⟨123, true, (109711/1000000)⟩⟩, ⟨.polynomial 2, [65, 41, 60, 52, 20], ⟨235, true, (209427/1000000)⟩⟩, ⟨.polynomial 3, [53, 34, 50, 42, 9], ⟨245, true, (104803/500000)⟩⟩, ⟨.polynomial 4, [51, 41, 50, 42, 16], ⟨146, true, (86589/500000)⟩⟩, ⟨.polynomial 5, [1, 31, 49, 34, 6], ⟨259, true, (55323/500000)⟩⟩, ⟨.polynomial 6, [45, 32, 42, 35, 7], ⟨359, true, (32547/200000)⟩⟩, ⟨.polynomial 7, [43, 2, 41, 38, 13], ⟨156, true, (453/3125)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (453/3125)⟩, ⟨359, true, (32547/200000)⟩, ⟨259, true, (55323/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨245, true, (104803/500000)⟩, ⟨235, true, (209427/1000000)⟩, ⟨123, true, (109711/1000000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 34, 40, 39, 12], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [47, 33, 42, 4, 12], ⟨147, true, (124929/1000000)⟩⟩, ⟨.polynomial 10, [46, 34, 43, 2, 13], ⟨157, true, (19583/200000)⟩⟩, ⟨.polynomial 11, [57, 45, 54, 48, 10], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [48, 52, 38, 61, 5, 54, 14], ⟨257, true, (106537/1000000)⟩⟩, ⟨.polynomial 13, [70, 53, 68, 58, 69, 7, 32], ⟨457, true, (107849/1000000)⟩⟩, ⟨.polynomial 14, [40, 51, 5, 49, 43, 48, 15], ⟨369, true, (96987/1000000)⟩⟩, ⟨.polynomial 15, [78, 45, 73, 61, 77, 52, 26], ⟨46, true, (55977/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (55977/500000)⟩, ⟨369, true, (96987/1000000)⟩, ⟨457, true, (107849/1000000)⟩, ⟨257, true, (106537/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (19583/200000)⟩, ⟨147, true, (124929/1000000)⟩, ⟨149, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 41, 13, 67, 74, 56, 36], ⟨379, true, (28199/250000)⟩⟩, ⟨.polynomial 17, [76, 42, 56, 68, 74, 0, 34], ⟨479, true, (101943/1000000)⟩⟩, ⟨.polynomial 18, [68, 41, 56, 58, 16, 0, 27], ⟨379, true, (115999/1000000)⟩⟩, ⟨.polynomial 19, [79, 74, 6], ⟨25, true, (292537/1000000)⟩⟩, ⟨.polynomial 20, [76, 75, 6], ⟨45, true, (293849/1000000)⟩⟩, ⟨.polynomial 21, [9, 67, 58], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [59, 7, 49], ⟨349, true, (282987/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨123, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (288863/1000000)⟩, ⟨349, true, (282987/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨45, true, (293849/1000000)⟩, ⟨25, true, (292537/1000000)⟩, ⟨379, true, (115999/1000000)⟩, ⟨479, true, (101943/1000000)⟩, ⟨379, true, (28199/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 25, [64], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [46, 13, 81, 86, 79, 67, 52], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [46, 67, 78, 87, 85, 24, 20], ⟨357, true, (118217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [47, 68, 79, 88, 7, 24, 57], ⟨457, true, (148917/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [43, 0, 84, 85, 42, 29], ⟨478, false, (74297/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [43, 58, 82, 14, 93, 8, 78], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [43, 68, 77, 0, 41, 40], ⟨126, false, (722479/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, false, (722479/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨478, false, (74297/125000)⟩, ⟨457, true, (148917/1000000)⟩, ⟨357, true, (118217/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, false, (722479/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨478, false, (74297/125000)⟩, ⟨457, true, (148917/1000000)⟩, ⟨357, true, (118217/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨349, true, (282987/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨25, true, (292537/1000000)⟩, ⟨379, true, (115999/1000000)⟩, ⟨369, true, (96987/1000000)⟩, ⟨157, true, (19583/200000)⟩, ⟨147, true, (124929/1000000)⟩, ⟨359, true, (32547/200000)⟩, ⟨146, true, (86589/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 21, 22, 25, 27, 34, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 51, 54, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 85, 86, 87, 88, 90, 93, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [25, 43, 49, 1, 8, 20], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [26, 44, 50, 2, 49, 43, 39], ⟨156, true, (212467/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [24, 7, 48, 49, 12, 46, 11], ⟨347, true, (88041/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [25, 8, 49, 50, 4, 43, 16], ⟨367, true, (26263/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [26, 9, 50, 51, 53, 21, 38], ⟨467, true, (53127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [25, 22, 45, 48, 21, 41, 38], ⟨569, true, (53389/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [26, 21, 45, 3, 16, 14], ⟨237, true, (146711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 21, 46, 11, 65, 18, 64], ⟨27, true, (118737/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (118737/1000000)⟩, ⟨237, true, (146711/1000000)⟩, ⟨569, true, (53389/500000)⟩, ⟨467, true, (53127/500000)⟩, ⟨367, true, (26263/200000)⟩, ⟨347, true, (88041/250000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨136, false, (23551/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 40, 4, 47, 52, 25], ⟨147, true, (5479/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 41, 5, 48, 51, 7], ⟨157, true, (118019/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 42, 6, 49, 26, 43, 4], ⟨579, true, (106191/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [13, 42, 46, 6, 21, 4, 62], ⟨236, true, (132049/1000000)⟩⟩, ⟨.polynomial 26, [67, 66, 15], ⟨45, true, (334917/1000000)⟩⟩, ⟨.polynomial 27, [1, 62, 56], ⟨234, true, (318049/1000000)⟩⟩, ⟨.polynomial 28, [53, 10, 46], ⟨136, true, (63463/200000)⟩⟩, ⟨.polynomial 29, [54, 27, 20], ⟨139, true, (81767/250000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (81767/250000)⟩, ⟨136, true, (63463/200000)⟩, ⟨234, true, (318049/1000000)⟩, ⟨45, true, (334917/1000000)⟩, ⟨236, true, (132049/1000000)⟩, ⟨579, true, (106191/1000000)⟩, ⟨157, true, (118019/1000000)⟩, ⟨147, true, (5479/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [2, 58, 24, 61, 36], ⟨235, true, (142987/500000)⟩⟩, ⟨.polynomial 31, [3, 2, 25, 60, 37], ⟨236, true, (2278/15625)⟩⟩, ⟨.polynomial 3, [4, 56, 68, 63, 38], ⟨245, true, (215109/1000000)⟩⟩, ⟨.polynomial 5, [0, 52, 67, 55, 26], ⟨259, true, (21227/125000)⟩⟩, ⟨.polynomial 6, [65, 53, 62, 56, 27], ⟨359, true, (247301/1000000)⟩⟩, ⟨.polynomial 32, [29, 12, 71, 60, 41], ⟨127, true, (50953/500000)⟩⟩, ⟨.polynomial 8, [66, 55, 6, 60, 28], ⟨149, true, (145543/1000000)⟩⟩, ⟨.polynomial 33, [9, 76, 67, 15, 31, 78, 46], ⟨37, true, (15841/100000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (15841/100000)⟩, ⟨149, true, (145543/1000000)⟩, ⟨127, true, (50953/500000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨259, true, (21227/125000)⟩, ⟨245, true, (215109/1000000)⟩, ⟨236, true, (2278/15625)⟩, ⟨235, true, (142987/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [57, 79, 1, 78, 60, 77, 31], ⟨79, true, (100763/1000000)⟩⟩, ⟨.polynomial 35, [14, 33, 71, 67, 5, 64, 43], ⟨257, true, (34853/250000)⟩⟩, ⟨.polynomial 14, [59, 69, 3, 67, 62, 11, 33], ⟨369, true, (168937/1000000)⟩⟩, ⟨.polynomial 36, [60, 70, 11, 64, 6, 44, 33], ⟨469, true, (113583/1000000)⟩⟩, ⟨.polynomial 37, [61, 25, 12, 31, 7, 19, 34], ⟨479, true, (3999/25000)⟩⟩, ⟨.polynomial 18, [15, 34, 73, 75, 37, 0, 52], ⟨379, true, (169197/1000000)⟩⟩, ⟨.polynomial 19, [22, 84, 4], ⟨25, true, (351149/1000000)⟩⟩, ⟨.polynomial 21, [13, 80, 74], ⟨234, true, (20737/62500)⟩⟩]
def state7 : List Endpoint := [⟨234, true, (20737/62500)⟩, ⟨25, true, (351149/1000000)⟩, ⟨379, true, (169197/1000000)⟩, ⟨479, true, (3999/25000)⟩, ⟨469, true, (113583/1000000)⟩, ⟨369, true, (168937/1000000)⟩, ⟨257, true, (34853/250000)⟩, ⟨79, true, (100763/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨234, true, (20737/62500)⟩, ⟨25, true, (351149/1000000)⟩, ⟨379, true, (169197/1000000)⟩, ⟨469, true, (113583/1000000)⟩, ⟨369, true, (168937/1000000)⟩, ⟨257, true, (34853/250000)⟩, ⟨79, true, (100763/1000000)⟩, ⟨37, true, (15841/100000)⟩, ⟨149, true, (145543/1000000)⟩, ⟨127, true, (50953/500000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨259, true, (21227/125000)⟩, ⟨236, true, (2278/15625)⟩, ⟨235, true, (142987/500000)⟩, ⟨136, true, (63463/200000)⟩, ⟨45, true, (334917/1000000)⟩, ⟨157, true, (118019/1000000)⟩, ⟨27, true, (118737/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 24, 32, 37, 38, 39, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 84, 85, 86, 87, 88, 89, 90] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [5, 9, 16], ⟨125, true, (359337/1000000)⟩⟩, ⟨.polynomial 22, [45, 5, 4], ⟨349, true, (2347/6250)⟩⟩, ⟨.polynomial 39, [43, 4, 21], ⟨139, true, (190133/500000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (20737/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [39, 51, 10, 21, 58, 17, 14], ⟨357, true, (305261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [39, 0, 57, 12, 55, 2, 42], ⟨179, true, (3087/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [38, 8, 12, 13, 21, 52, 44], ⟨457, true, (2564/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 51, 55, 19, 3, 32], ⟨136, false, (23309/40000)⟩⟩]
def state8 : List Endpoint := [⟨136, false, (23309/40000)⟩, ⟨457, true, (2564/15625)⟩, ⟨179, true, (3087/25000)⟩, ⟨357, true, (305261/1000000)⟩, ⟨123, true, (20737/62500)⟩, ⟨139, true, (190133/500000)⟩, ⟨349, true, (2347/6250)⟩, ⟨125, true, (359337/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [38, 52, 56, 20, 7, 51, 48], ⟨156, true, (214679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [39, 53, 57, 21, 20, 19, 47], ⟨569, true, (125567/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [37, 4, 57, 19, 10, 55, 8], ⟨347, true, (399589/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [38, 5, 58, 20, 23, 25, 15], ⟨367, true, (89169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [38, 51, 54, 56, 8, 61, 11], ⟨126, true, (37791/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [38, 35, 27, 57, 13, 9], ⟨236, true, (77661/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 30, 55, 9, 70, 15, 69], ⟨27, true, (126297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [35, 31, 56, 10, 41, 36], ⟨457, false, (84459/250000)⟩⟩]
def state9 : List Endpoint := [⟨457, false, (84459/250000)⟩, ⟨27, true, (126297/1000000)⟩, ⟨236, true, (77661/500000)⟩, ⟨126, true, (37791/100000)⟩, ⟨367, true, (89169/500000)⟩, ⟨347, true, (399589/1000000)⟩, ⟨569, true, (125567/1000000)⟩, ⟨156, true, (214679/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 52, 4, 57, 12, 3], ⟨127, true, (7079/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 53, 5, 58, 62, 39], ⟨147, true, (138397/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 54, 6, 59, 61, 9], ⟨157, true, (119597/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 55, 7, 60, 29, 56, 9], ⟨579, true, (122823/1000000)⟩⟩, ⟨.polynomial 40, [5, 72, 25], ⟨25, true, (358709/1000000)⟩⟩, ⟨.polynomial 26, [74, 73, 14], ⟨45, true, (21881/62500)⟩⟩, ⟨.polynomial 41, [75, 73, 4], ⟨14, true, (324397/1000000)⟩⟩, ⟨.polynomial 27, [9, 71, 67], ⟨234, true, (170661/500000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (170661/500000)⟩, ⟨14, true, (324397/1000000)⟩, ⟨45, true, (21881/62500)⟩, ⟨25, true, (358709/1000000)⟩, ⟨579, true, (122823/1000000)⟩, ⟨157, true, (119597/1000000)⟩, ⟨147, true, (138397/1000000)⟩, ⟨127, true, (7079/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 42, [29, 7, 5], ⟨125, true, (372273/1000000)⟩⟩, ⟨.polynomial 28, [66, 13, 61], ⟨136, true, (182169/500000)⟩⟩, ⟨.polynomial 29, [67, 28, 20], ⟨139, true, (385677/1000000)⟩⟩, ⟨.polynomial 30, [3, 70, 23, 73, 52], ⟨235, true, (78459/250000)⟩⟩, ⟨.polynomial 31, [4, 2, 24, 72, 53], ⟨236, true, (44271/250000)⟩⟩, ⟨.polynomial 43, [75, 37, 74, 67, 53], ⟨145, true, (127337/1000000)⟩⟩, ⟨.polynomial 44, [9, 76, 8, 2, 64], ⟨245, true, (14971/62500)⟩⟩, ⟨.polynomial 5, [0, 68, 6, 69, 52], ⟨259, true, (185941/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (185941/1000000)⟩, ⟨245, true, (14971/62500)⟩, ⟨145, true, (127337/1000000)⟩, ⟨236, true, (44271/250000)⟩, ⟨235, true, (78459/250000)⟩, ⟨139, true, (385677/1000000)⟩, ⟨136, true, (182169/500000)⟩, ⟨125, true, (372273/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨259, true, (185941/1000000)⟩, ⟨145, true, (127337/1000000)⟩, ⟨236, true, (44271/250000)⟩, ⟨235, true, (78459/250000)⟩, ⟨139, true, (385677/1000000)⟩, ⟨136, true, (182169/500000)⟩, ⟨234, true, (170661/500000)⟩, ⟨14, true, (324397/1000000)⟩, ⟨45, true, (21881/62500)⟩, ⟨25, true, (358709/1000000)⟩, ⟨579, true, (122823/1000000)⟩, ⟨157, true, (119597/1000000)⟩, ⟨147, true, (138397/1000000)⟩, ⟨127, true, (7079/62500)⟩, ⟨457, false, (84459/250000)⟩, ⟨347, true, (399589/1000000)⟩, ⟨457, true, (2564/15625)⟩, ⟨179, true, (3087/25000)⟩, ⟨357, true, (305261/1000000)⟩, ⟨123, true, (20737/62500)⟩, ⟨257, true, (34853/250000)⟩, ⟨359, true, (247301/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 25, 26, 27, 28, 37, 42, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 45, [55, 46, 7, 19, 30], ⟨13, true, (39287/200000)⟩⟩, ⟨.polynomial 8, [47, 40, 5, 2, 24], ⟨149, true, (2463/15625)⟩⟩, ⟨.polynomial 46, [56, 20, 55, 17, 16], ⟨37, true, (12127/62500)⟩⟩, ⟨.polynomial 47, [42, 0, 7, 56, 24, 55, 26], ⟨79, true, (106673/1000000)⟩⟩, ⟨.polynomial 48, [13, 46, 24, 3, 57, 23, 27], ⟨27, true, (15881/125000)⟩⟩, ⟨.polynomial 35, [15, 24, 53, 49, 5, 47, 31], ⟨257, true, (15619/100000)⟩⟩, ⟨.polynomial 14, [45, 51, 4, 49, 46, 11, 30], ⟨369, true, (93451/500000)⟩⟩, ⟨.polynomial 36, [46, 52, 11, 48, 28, 32, 30], ⟨469, true, (60571/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (60571/500000)⟩, ⟨369, true, (93451/500000)⟩, ⟨257, true, (15619/100000)⟩, ⟨27, true, (15881/125000)⟩, ⟨79, true, (106673/1000000)⟩, ⟨37, true, (12127/62500)⟩, ⟨149, true, (2463/15625)⟩, ⟨13, true, (39287/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [47, 23, 12, 24, 29, 20, 31], ⟨479, true, (186789/1000000)⟩⟩, ⟨.polynomial 18, [15, 26, 55, 57, 28, 0, 39], ⟨379, true, (192429/1000000)⟩⟩, ⟨.polynomial 19, [5, 63, 4], ⟨25, true, (188119/500000)⟩⟩, ⟨.polynomial 49, [8, 64, 29], ⟨35, true, (592293/1000000)⟩⟩, ⟨.polynomial 21, [14, 61, 57], ⟨234, true, (90771/250000)⟩⟩, ⟨.polynomial 38, [7, 26, 24], ⟨125, true, (389051/1000000)⟩⟩, ⟨.polynomial 22, [59, 7, 6], ⟨349, true, (100261/250000)⟩⟩, ⟨.polynomial 39, [57, 5, 32], ⟨139, true, (408909/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (408909/1000000)⟩, ⟨349, true, (100261/250000)⟩, ⟨125, true, (389051/1000000)⟩, ⟨234, true, (90771/250000)⟩, ⟨35, true, (592293/1000000)⟩, ⟨25, true, (188119/500000)⟩, ⟨379, true, (192429/1000000)⟩, ⟨479, true, (186789/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [3], ⟨123, true, (90771/250000)⟩⟩, ⟨.polynomial 24, [18], ⟨134, false, (872663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [55, 66, 14, 13, 6, 21, 39], ⟨357, true, (321511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 0, 72, 16, 70, 3, 58], ⟨179, true, (126519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [54, 10, 16, 17, 28, 67, 60], ⟨457, true, (87791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 66, 70, 23, 4, 3], ⟨136, false, (115113/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 67, 71, 24, 8, 66, 23], ⟨156, true, (221617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 68, 72, 25, 17, 4, 2], ⟨567, true, (11543/62500)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (11543/62500)⟩, ⟨156, true, (221617/1000000)⟩, ⟨136, false, (115113/200000)⟩, ⟨457, true, (87791/500000)⟩, ⟨179, true, (126519/1000000)⟩, ⟨357, true, (321511/1000000)⟩, ⟨134, false, (872663/1000000)⟩, ⟨123, true, (90771/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [56, 69, 73, 26, 24, 45, 64], ⟨569, true, (127839/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [54, 5, 73, 38, 12, 71, 10], ⟨347, true, (425429/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [55, 6, 74, 39, 28, 31, 19], ⟨367, true, (42003/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [55, 68, 70, 72, 10, 77, 13], ⟨126, true, (50329/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [10, 53, 33, 73, 15, 11], ⟨236, true, (95141/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [52, 40, 71, 10, 85, 18, 84], ⟨27, true, (64767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [53, 41, 72, 11, 58, 54], ⟨457, false, (167123/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 69, 4, 73, 14, 3], ⟨127, true, (30931/250000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (30931/250000)⟩, ⟨457, false, (167123/500000)⟩, ⟨27, true, (64767/500000)⟩, ⟨236, true, (95141/500000)⟩, ⟨126, true, (50329/125000)⟩, ⟨367, true, (42003/200000)⟩, ⟨347, true, (425429/1000000)⟩, ⟨569, true, (127839/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨127, true, (30931/250000)⟩, ⟨457, false, (167123/500000)⟩, ⟨27, true, (64767/500000)⟩, ⟨236, true, (95141/500000)⟩, ⟨126, true, (50329/125000)⟩, ⟨367, true, (42003/200000)⟩, ⟨347, true, (425429/1000000)⟩, ⟨569, true, (127839/1000000)⟩, ⟨567, true, (11543/62500)⟩, ⟨156, true, (221617/1000000)⟩, ⟨136, false, (115113/200000)⟩, ⟨457, true, (87791/500000)⟩, ⟨179, true, (126519/1000000)⟩, ⟨357, true, (321511/1000000)⟩, ⟨134, false, (872663/1000000)⟩, ⟨123, true, (90771/250000)⟩, ⟨379, true, (192429/1000000)⟩, ⟨257, true, (15619/100000)⟩, ⟨149, true, (2463/15625)⟩, ⟨359, true, (247301/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (86589/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 26, 30, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 35, 5, 39, 43, 23], ⟨147, true, (70059/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 36, 6, 40, 42, 10], ⟨157, true, (61103/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 37, 7, 41, 21, 38, 9], ⟨579, true, (123561/1000000)⟩⟩, ⟨.polynomial 40, [5, 52, 20], ⟨25, true, (94681/250000)⟩⟩, ⟨.polynomial 26, [54, 53, 15], ⟨45, true, (180791/500000)⟩⟩, ⟨.polynomial 41, [55, 53, 4], ⟨14, true, (163059/500000)⟩⟩, ⟨.polynomial 27, [9, 52, 48], ⟨234, true, (188141/500000)⟩⟩, ⟨.polynomial 42, [24, 7, 5], ⟨125, true, (10053/25000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (10053/25000)⟩, ⟨234, true, (188141/500000)⟩, ⟨14, true, (163059/500000)⟩, ⟨45, true, (180791/500000)⟩, ⟨25, true, (94681/250000)⟩, ⟨579, true, (123561/1000000)⟩, ⟨157, true, (61103/500000)⟩, ⟨147, true, (70059/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [21, 47, 6], ⟨135, true, (536717/1000000)⟩⟩, ⟨.polynomial 28, [48, 14, 44], ⟨136, true, (79203/200000)⟩⟩, ⟨.polynomial 29, [49, 26, 22], ⟨139, true, (102987/250000)⟩⟩, ⟨.polynomial 30, [4, 2, 26, 55, 25], ⟨235, true, (86877/250000)⟩⟩, ⟨.polynomial 31, [5, 2, 27, 54, 26], ⟨236, true, (4189/20000)⟩⟩, ⟨.polynomial 43, [57, 31, 56, 50, 38], ⟨145, true, (131421/1000000)⟩⟩, ⟨.polynomial 44, [10, 58, 9, 2, 47], ⟨245, true, (263911/1000000)⟩⟩, ⟨.polynomial 5, [0, 51, 7, 52, 37], ⟨259, true, (202421/1000000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (202421/1000000)⟩, ⟨245, true, (263911/1000000)⟩, ⟨145, true, (131421/1000000)⟩, ⟨236, true, (4189/20000)⟩, ⟨235, true, (86877/250000)⟩, ⟨139, true, (102987/250000)⟩, ⟨136, true, (79203/200000)⟩, ⟨135, true, (536717/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [60, 52, 7, 53, 38], ⟨359, true, (247913/1000000)⟩⟩, ⟨.polynomial 45, [68, 60, 11, 32, 44], ⟨13, true, (208729/1000000)⟩⟩, ⟨.polynomial 8, [61, 54, 7, 4, 39], ⟨149, true, (32921/200000)⟩⟩, ⟨.polynomial 10, [10, 54, 58, 28, 29], ⟨157, true, (122531/1000000)⟩⟩, ⟨.polynomial 46, [70, 33, 69, 26, 21], ⟨37, true, (207827/1000000)⟩⟩, ⟨.polynomial 47, [57, 0, 10, 70, 4, 69, 42], ⟨79, true, (1399/12500)⟩⟩, ⟨.polynomial 51, [66, 26, 8, 9, 13, 68, 36], ⟨256, true, (108733/500000)⟩⟩, ⟨.polynomial 48, [19, 62, 40, 5, 72, 38, 44], ⟨27, true, (1409/10000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (1409/10000)⟩, ⟨256, true, (108733/500000)⟩, ⟨79, true, (1399/12500)⟩, ⟨37, true, (207827/1000000)⟩, ⟨157, true, (122531/1000000)⟩, ⟨149, true, (32921/200000)⟩, ⟨13, true, (208729/1000000)⟩, ⟨359, true, (247913/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [9, 63, 35, 39, 41, 67, 45], ⟨247, true, (136401/500000)⟩⟩, ⟨.polynomial 53, [2, 64, 33, 40, 42, 15, 46], ⟨267, true, (51711/250000)⟩⟩, ⟨.polynomial 35, [23, 41, 71, 17, 10, 65, 50], ⟨257, true, (164641/1000000)⟩⟩, ⟨.polynomial 14, [63, 69, 8, 67, 64, 17, 49], ⟨369, true, (198649/1000000)⟩⟩, ⟨.polynomial 36, [64, 70, 17, 66, 11, 51, 49], ⟨469, true, (62339/500000)⟩⟩, ⟨.polynomial 37, [65, 35, 18, 40, 12, 28, 50], ⟨479, true, (203373/1000000)⟩⟩, ⟨.polynomial 18, [23, 42, 73, 75, 45, 0, 57], ⟨379, true, (106099/500000)⟩⟩, ⟨.polynomial 19, [7, 80, 4], ⟨25, true, (398541/1000000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (398541/1000000)⟩, ⟨379, true, (106099/500000)⟩, ⟨479, true, (203373/1000000)⟩, ⟨469, true, (62339/500000)⟩, ⟨369, true, (198649/1000000)⟩, ⟨257, true, (164641/1000000)⟩, ⟨267, true, (51711/250000)⟩, ⟨247, true, (136401/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [11, 81, 45], ⟨35, true, (311169/500000)⟩⟩, ⟨.polynomial 21, [20, 79, 75], ⟨234, true, (7909/20000)⟩⟩, ⟨.polynomial 54, [9, 34, 33], ⟨124, true, (134161/250000)⟩⟩, ⟨.polynomial 38, [8, 35, 15], ⟨125, true, (25681/62500)⟩⟩, ⟨.polynomial 22, [78, 8, 7], ⟨349, true, (416327/1000000)⟩⟩, ⟨.polynomial 55, [50, 76, 17], ⟨135, true, (268521/500000)⟩⟩, ⟨.polynomial 39, [77, 7, 50], ⟨139, true, (431717/1000000)⟩⟩, ⟨.polynomial 23, [5], ⟨123, true, (7909/20000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (7909/20000)⟩, ⟨139, true, (431717/1000000)⟩, ⟨135, true, (268521/500000)⟩, ⟨349, true, (416327/1000000)⟩, ⟨125, true, (25681/62500)⟩, ⟨124, true, (134161/250000)⟩, ⟨234, true, (7909/20000)⟩, ⟨35, true, (311169/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨123, true, (7909/20000)⟩, ⟨139, true, (431717/1000000)⟩, ⟨135, true, (268521/500000)⟩, ⟨349, true, (416327/1000000)⟩, ⟨125, true, (25681/62500)⟩, ⟨124, true, (134161/250000)⟩, ⟨234, true, (7909/20000)⟩, ⟨35, true, (311169/500000)⟩, ⟨25, true, (398541/1000000)⟩, ⟨379, true, (106099/500000)⟩, ⟨369, true, (198649/1000000)⟩, ⟨257, true, (164641/1000000)⟩, ⟨267, true, (51711/250000)⟩, ⟨247, true, (136401/500000)⟩, ⟨27, true, (1409/10000)⟩, ⟨79, true, (1399/12500)⟩, ⟨37, true, (207827/1000000)⟩, ⟨157, true, (122531/1000000)⟩, ⟨149, true, (32921/200000)⟩, ⟨359, true, (247913/1000000)⟩, ⟨259, true, (202421/1000000)⟩, ⟨145, true, (131421/1000000)⟩, ⟨236, true, (4189/20000)⟩, ⟨235, true, (86877/250000)⟩, ⟨136, true, (79203/200000)⟩, ⟨45, true, (180791/500000)⟩, ⟨127, true, (30931/250000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 35, 40, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [21], ⟨134, false, (868579/1000000)⟩⟩, ⟨.polynomial 25, [3], ⟨345, false, (231479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [42, 52, 17, 16, 9, 25, 21], ⟨357, true, (5234/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 0, 57, 19, 55, 4, 45], ⟨179, true, (128939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [41, 13, 19, 20, 29, 53, 47], ⟨457, true, (23213/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [40, 52, 56, 27, 5, 4], ⟨136, false, (568071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [41, 53, 57, 28, 11, 54], ⟨146, true, (173411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 54, 58, 29, 11, 9, 28], ⟨156, true, (113979/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (113979/500000)⟩, ⟨146, true, (173411/1000000)⟩, ⟨136, false, (568071/1000000)⟩, ⟨457, true, (23213/125000)⟩, ⟨179, true, (128939/1000000)⟩, ⟨357, true, (5234/15625)⟩, ⟨345, false, (231479/500000)⟩, ⟨134, false, (868579/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 55, 59, 30, 19, 5, 3], ⟨567, true, (195327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [44, 56, 60, 31, 29, 28, 52], ⟨569, true, (130247/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [42, 6, 60, 36, 16, 58, 13], ⟨347, true, (224697/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [43, 7, 61, 37, 33, 35, 21], ⟨367, true, (187/800)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [10, 56, 58, 59, 12, 17, 16], ⟨126, true, (106729/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [12, 6, 37, 60, 19, 13], ⟨236, true, (2783/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [42, 31, 59, 11, 12, 43], ⟨457, false, (4129/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 56, 3, 60, 15, 2], ⟨127, true, (134631/1000000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (134631/1000000)⟩, ⟨457, false, (4129/12500)⟩, ⟨236, true, (2783/12500)⟩, ⟨126, true, (106729/250000)⟩, ⟨367, true, (187/800)⟩, ⟨347, true, (224697/500000)⟩, ⟨569, true, (130247/1000000)⟩, ⟨567, true, (195327/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [10, 57, 4, 61, 10], ⟨367, false, (382071/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 58, 5, 62, 65, 10], ⟨147, true, (28401/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 59, 6, 63, 20, 10], ⟨157, true, (125239/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 60, 7, 64, 38, 61, 9], ⟨579, true, (62229/500000)⟩⟩, ⟨.polynomial 26, [75, 74, 15], ⟨45, true, (46463/125000)⟩⟩, ⟨.polynomial 41, [76, 74, 3], ⟨14, true, (65601/200000)⟩⟩, ⟨.polynomial 27, [8, 73, 69], ⟨234, true, (1277/3125)⟩⟩, ⟨.polynomial 56, [36, 7, 5], ⟨124, true, (274719/500000)⟩⟩]
def state23 : List Endpoint := [⟨124, true, (274719/500000)⟩, ⟨234, true, (1277/3125)⟩, ⟨14, true, (65601/200000)⟩, ⟨45, true, (46463/125000)⟩, ⟨579, true, (62229/500000)⟩, ⟨157, true, (125239/1000000)⟩, ⟨147, true, (28401/200000)⟩, ⟨367, false, (382071/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [35, 8, 5], ⟨125, true, (424511/1000000)⟩⟩, ⟨.polynomial 57, [9, 37, 66], ⟨126, true, (17379/40000)⟩⟩, ⟨.polynomial 50, [23, 71, 7], ⟨135, true, (110643/200000)⟩⟩, ⟨.polynomial 28, [72, 15, 68], ⟨136, true, (1679/4000)⟩⟩, ⟨.polynomial 29, [73, 37, 24], ⟨139, true, (434137/1000000)⟩⟩, ⟨.polynomial 30, [6, 2, 29, 78, 28], ⟨235, true, (77459/200000)⟩⟩, ⟨.polynomial 31, [7, 2, 30, 77, 29], ⟨236, true, (239821/1000000)⟩⟩, ⟨.polynomial 4, [7, 78, 82, 79, 66], ⟨146, true, (87607/500000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (87607/500000)⟩, ⟨236, true, (239821/1000000)⟩, ⟨235, true, (77459/200000)⟩, ⟨139, true, (434137/1000000)⟩, ⟨136, true, (1679/4000)⟩, ⟨135, true, (110643/200000)⟩, ⟨126, true, (17379/40000)⟩, ⟨125, true, (424511/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨146, true, (87607/500000)⟩, ⟨236, true, (239821/1000000)⟩, ⟨235, true, (77459/200000)⟩, ⟨139, true, (434137/1000000)⟩, ⟨136, true, (1679/4000)⟩, ⟨135, true, (110643/200000)⟩, ⟨126, true, (17379/40000)⟩, ⟨125, true, (424511/1000000)⟩, ⟨234, true, (1277/3125)⟩, ⟨14, true, (65601/200000)⟩, ⟨45, true, (46463/125000)⟩, ⟨579, true, (62229/500000)⟩, ⟨367, false, (382071/1000000)⟩, ⟨457, false, (4129/12500)⟩, ⟨347, true, (224697/500000)⟩, ⟨567, true, (195327/1000000)⟩, ⟨136, false, (568071/1000000)⟩, ⟨457, true, (23213/125000)⟩, ⟨179, true, (128939/1000000)⟩, ⟨357, true, (5234/15625)⟩, ⟨134, false, (868579/1000000)⟩, ⟨123, true, (7909/20000)⟩, ⟨25, true, (398541/1000000)⟩, ⟨257, true, (164641/1000000)⟩, ⟨149, true, (32921/200000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 21, 23, 26, 27, 28, 29, 31, 32, 40, 43, 50, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [47, 24, 46, 41, 29], ⟨145, true, (133777/1000000)⟩⟩, ⟨.polynomial 44, [23, 48, 11, 3, 38], ⟨245, true, (58221/200000)⟩⟩, ⟨.polynomial 5, [0, 42, 9, 43, 29], ⟨259, true, (217491/1000000)⟩⟩, ⟨.polynomial 6, [50, 43, 8, 44, 30], ⟨359, true, (3952/15625)⟩⟩, ⟨.polynomial 45, [58, 50, 13, 25, 35], ⟨13, true, (221623/1000000)⟩⟩, ⟨.polynomial 58, [26, 44, 11, 48, 21], ⟨127, true, (33967/250000)⟩⟩, ⟨.polynomial 8, [52, 46, 9, 5, 32], ⟨149, true, (42517/250000)⟩⟩, ⟨.polynomial 9, [53, 46, 50, 7, 23], ⟨147, true, (1423/10000)⟩⟩]
def state25 : List Endpoint := [⟨147, true, (1423/10000)⟩, ⟨149, true, (42517/250000)⟩, ⟨127, true, (33967/250000)⟩, ⟨13, true, (221623/1000000)⟩, ⟨359, true, (3952/15625)⟩, ⟨259, true, (217491/1000000)⟩, ⟨245, true, (58221/200000)⟩, ⟨145, true, (133777/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [61, 27, 60, 22, 21], ⟨37, true, (44167/200000)⟩⟩, ⟨.polynomial 59, [28, 48, 52, 24, 21], ⟨157, true, (129081/1000000)⟩⟩, ⟨.polynomial 47, [50, 1, 13, 62, 6, 61, 36], ⟨79, true, (117107/1000000)⟩⟩, ⟨.polynomial 48, [33, 54, 34, 6, 63, 32, 37], ⟨27, true, (76511/500000)⟩⟩, ⟨.polynomial 60, [10, 16, 54, 33, 61, 17, 32], ⟨256, true, (121127/500000)⟩⟩, ⟨.polynomial 52, [11, 56, 30, 34, 36, 59, 39], ⟨247, true, (148939/500000)⟩⟩, ⟨.polynomial 53, [1, 57, 29, 35, 37, 18, 40], ⟨267, true, (234229/1000000)⟩⟩, ⟨.polynomial 35, [26, 36, 63, 20, 12, 58, 43], ⟨257, true, (87603/500000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (87603/500000)⟩, ⟨267, true, (234229/1000000)⟩, ⟨247, true, (148939/500000)⟩, ⟨256, true, (121127/500000)⟩, ⟨27, true, (76511/500000)⟩, ⟨79, true, (117107/1000000)⟩, ⟨157, true, (129081/1000000)⟩, ⟨37, true, (44167/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 14, [56, 61, 9, 60, 57, 20, 43], ⟨369, true, (207523/1000000)⟩⟩, ⟨.polynomial 36, [57, 62, 20, 59, 13, 17, 43], ⟨469, true, (129459/1000000)⟩⟩, ⟨.polynomial 37, [58, 32, 21, 35, 14, 10, 44], ⟨479, true, (219703/1000000)⟩⟩, ⟨.polynomial 18, [27, 37, 65, 67, 40, 0, 50], ⟨379, true, (116437/500000)⟩⟩, ⟨.polynomial 19, [8, 72, 4], ⟨25, true, (105307/250000)⟩⟩, ⟨.polynomial 49, [12, 73, 40], ⟨35, true, (648811/1000000)⟩⟩, ⟨.polynomial 61, [75, 73, 14], ⟨14, true, (3283/10000)⟩⟩, ⟨.polynomial 21, [24, 72, 68], ⟨234, true, (425821/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (425821/1000000)⟩, ⟨14, true, (3283/10000)⟩, ⟨35, true, (648811/1000000)⟩, ⟨25, true, (105307/250000)⟩, ⟨379, true, (116437/500000)⟩, ⟨479, true, (219703/1000000)⟩, ⟨469, true, (129459/1000000)⟩, ⟨369, true, (207523/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [10, 18, 16], ⟨124, true, (288023/500000)⟩⟩, ⟨.polynomial 38, [9, 19, 15], ⟨125, true, (88031/200000)⟩⟩, ⟨.polynomial 62, [20, 11, 65], ⟨126, true, (463097/1000000)⟩⟩, ⟨.polynomial 22, [72, 10, 9], ⟨349, true, (214991/500000)⟩⟩, ⟨.polynomial 55, [47, 71, 18], ⟨135, true, (557057/1000000)⟩⟩, ⟨.polynomial 39, [72, 9, 47], ⟨139, true, (454813/1000000)⟩⟩, ⟨.polynomial 63, [7, 64], ⟨15, true, (58831/500000)⟩⟩, ⟨.polynomial 23, [7], ⟨123, true, (425821/1000000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (425821/1000000)⟩, ⟨15, true, (58831/500000)⟩, ⟨139, true, (454813/1000000)⟩, ⟨135, true, (557057/1000000)⟩, ⟨349, true, (214991/500000)⟩, ⟨126, true, (463097/1000000)⟩, ⟨125, true, (88031/200000)⟩, ⟨124, true, (288023/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [31], ⟨134, false, (866223/1000000)⟩⟩, ⟨.polynomial 25, [4], ⟨345, false, (442943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [72, 82, 23, 22, 12, 36, 30], ⟨357, true, (176231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 0, 87, 26, 85, 5, 75], ⟨179, true, (13139/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 16, 25, 27, 46, 83, 77], ⟨457, true, (98139/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 82, 86, 38, 25, 28, 90], ⟨67, true, (119471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [71, 83, 87, 39, 6, 5], ⟨136, false, (562099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [72, 84, 88, 40, 14, 85], ⟨146, true, (178963/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (178963/1000000)⟩, ⟨136, false, (562099/1000000)⟩, ⟨67, true, (119471/1000000)⟩, ⟨457, true, (98139/500000)⟩, ⟨179, true, (13139/100000)⟩, ⟨357, true, (176231/500000)⟩, ⟨345, false, (442943/1000000)⟩, ⟨134, false, (866223/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨146, true, (178963/1000000)⟩, ⟨136, false, (562099/1000000)⟩, ⟨67, true, (119471/1000000)⟩, ⟨457, true, (98139/500000)⟩, ⟨179, true, (13139/100000)⟩, ⟨357, true, (176231/500000)⟩, ⟨345, false, (442943/1000000)⟩, ⟨134, false, (866223/1000000)⟩, ⟨123, true, (425821/1000000)⟩, ⟨15, true, (58831/500000)⟩, ⟨135, true, (557057/1000000)⟩, ⟨349, true, (214991/500000)⟩, ⟨126, true, (463097/1000000)⟩, ⟨125, true, (88031/200000)⟩, ⟨234, true, (425821/1000000)⟩, ⟨25, true, (105307/250000)⟩, ⟨379, true, (116437/500000)⟩, ⟨369, true, (207523/1000000)⟩, ⟨257, true, (87603/500000)⟩, ⟨267, true, (234229/1000000)⟩, ⟨247, true, (148939/500000)⟩, ⟨157, true, (129081/1000000)⟩, ⟨37, true, (44167/200000)⟩, ⟨147, true, (1423/10000)⟩, ⟨149, true, (42517/250000)⟩, ⟨127, true, (33967/250000)⟩, ⟨359, true, (3952/15625)⟩, ⟨259, true, (217491/1000000)⟩, ⟨145, true, (133777/1000000)⟩, ⟨236, true, (239821/1000000)⟩, ⟨136, true, (1679/4000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 19, 20, 23, 24, 25, 26, 30, 31, 32, 33, 34, 36, 37, 39, 41, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 50, 54, 29, 13, 10, 28], ⟨156, true, (118297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 51, 55, 30, 19, 6, 4], ⟨567, true, (1299/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [41, 52, 56, 31, 29, 28, 48], ⟨569, true, (133077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [39, 7, 56, 28, 17, 54, 14], ⟨347, true, (235579/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [40, 8, 57, 29, 33, 34, 21], ⟨367, true, (250149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [12, 5, 35, 55, 19, 13], ⟨236, true, (252059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [13, 29, 54, 2, 13], ⟨147, false, (60413/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [39, 28, 55, 12, 13, 40], ⟨457, false, (63773/200000)⟩⟩]
def state30 : List Endpoint := [⟨457, false, (63773/200000)⟩, ⟨147, false, (60413/200000)⟩, ⟨236, true, (252059/1000000)⟩, ⟨367, true, (250149/1000000)⟩, ⟨347, true, (235579/500000)⟩, ⟨569, true, (133077/1000000)⟩, ⟨567, true, (1299/6250)⟩, ⟨156, true, (118297/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 52, 3, 56, 16, 20], ⟨127, true, (2298/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [10, 53, 4, 57, 41, 58], ⟨357, false, (467033/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [11, 54, 5, 58, 11], ⟨367, false, (376099/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 55, 6, 59, 62, 11], ⟨147, true, (9027/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 56, 7, 60, 22, 11], ⟨157, true, (13131/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 57, 8, 61, 39, 58, 10], ⟨579, true, (126091/1000000)⟩⟩, ⟨.polynomial 64, [36, 71, 19], ⟨35, true, (666297/1000000)⟩⟩, ⟨.polynomial 26, [73, 72, 18], ⟨45, true, (191139/500000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (191139/500000)⟩, ⟨35, true, (666297/1000000)⟩, ⟨579, true, (126091/1000000)⟩, ⟨157, true, (13131/100000)⟩, ⟨147, true, (9027/62500)⟩, ⟨367, false, (376099/1000000)⟩, ⟨357, false, (467033/1000000)⟩, ⟨127, true, (2298/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [72, 18, 60], ⟨16, true, (305471/1000000)⟩⟩, ⟨.polynomial 27, [11, 71, 67], ⟨234, true, (438059/1000000)⟩⟩, ⟨.polynomial 56, [38, 9, 6], ⟨124, true, (294691/500000)⟩⟩, ⟨.polynomial 42, [37, 10, 6], ⟨125, true, (113397/250000)⟩⟩, ⟨.polynomial 57, [11, 39, 64], ⟨126, true, (474301/1000000)⟩⟩, ⟨.polynomial 66, [17, 69, 9], ⟨134, true, (70859/100000)⟩⟩, ⟨.polynomial 50, [27, 70, 9], ⟨135, true, (144193/250000)⟩⟩, ⟨.polynomial 28, [71, 18, 67], ⟨136, true, (436149/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (436149/1000000)⟩, ⟨135, true, (144193/250000)⟩, ⟨134, true, (70859/100000)⟩, ⟨126, true, (474301/1000000)⟩, ⟨125, true, (113397/250000)⟩, ⟨124, true, (294691/500000)⟩, ⟨234, true, (438059/1000000)⟩, ⟨16, true, (305471/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [72, 40, 28], ⟨139, true, (28579/62500)⟩⟩, ⟨.polynomial 30, [7, 2, 33, 77, 32], ⟨235, true, (13401/31250)⟩⟩, ⟨.polynomial 31, [8, 2, 34, 76, 33], ⟨236, true, (133141/500000)⟩⟩, ⟨.polynomial 4, [8, 77, 81, 5, 66], ⟨146, true, (91449/500000)⟩⟩, ⟨.polynomial 43, [80, 52, 6, 74, 63], ⟨145, true, (68633/500000)⟩⟩, ⟨.polynomial 44, [44, 81, 13, 3, 71], ⟨245, true, (64223/200000)⟩⟩, ⟨.polynomial 67, [14, 75, 39, 76, 63], ⟨59, true, (75971/500000)⟩⟩, ⟨.polynomial 5, [1, 76, 11, 77, 64], ⟨259, true, (29431/125000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (29431/125000)⟩, ⟨59, true, (75971/500000)⟩, ⟨245, true, (64223/200000)⟩, ⟨145, true, (68633/500000)⟩, ⟨146, true, (91449/500000)⟩, ⟨236, true, (133141/500000)⟩, ⟨235, true, (13401/31250)⟩, ⟨139, true, (28579/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨259, true, (29431/125000)⟩, ⟨59, true, (75971/500000)⟩, ⟨245, true, (64223/200000)⟩, ⟨145, true, (68633/500000)⟩, ⟨146, true, (91449/500000)⟩, ⟨236, true, (133141/500000)⟩, ⟨235, true, (13401/31250)⟩, ⟨139, true, (28579/62500)⟩, ⟨136, true, (436149/1000000)⟩, ⟨135, true, (144193/250000)⟩, ⟨134, true, (70859/100000)⟩, ⟨126, true, (474301/1000000)⟩, ⟨234, true, (438059/1000000)⟩, ⟨16, true, (305471/1000000)⟩, ⟨45, true, (191139/500000)⟩, ⟨35, true, (666297/1000000)⟩, ⟨579, true, (126091/1000000)⟩, ⟨367, false, (376099/1000000)⟩, ⟨357, false, (467033/1000000)⟩, ⟨457, false, (63773/200000)⟩, ⟨147, false, (60413/200000)⟩, ⟨347, true, (235579/500000)⟩, ⟨567, true, (1299/6250)⟩, ⟨136, false, (562099/1000000)⟩, ⟨457, true, (98139/500000)⟩, ⟨179, true, (13139/100000)⟩, ⟨357, true, (176231/500000)⟩, ⟨134, false, (866223/1000000)⟩, ⟨123, true, (425821/1000000)⟩, ⟨25, true, (105307/250000)⟩, ⟨379, true, (116437/500000)⟩, ⟨257, true, (87603/500000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 24, 25, 28, 30, 33, 35, 36, 37, 39, 40, 47, 48, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 6, [52, 46, 9, 47, 34], ⟨359, true, (260087/1000000)⟩⟩, ⟨.polynomial 68, [60, 9, 14, 29, 33], ⟨13, true, (236183/1000000)⟩⟩, ⟨.polynomial 58, [30, 47, 13, 51, 25], ⟨127, true, (74463/500000)⟩⟩, ⟨.polynomial 8, [13, 49, 10, 6, 36], ⟨149, true, (89227/500000)⟩⟩, ⟨.polynomial 9, [14, 49, 53, 8, 27], ⟨147, true, (147497/1000000)⟩⟩, ⟨.polynomial 46, [63, 31, 62, 26, 24], ⟨37, true, (30027/125000)⟩⟩, ⟨.polynomial 59, [32, 51, 55, 28, 23], ⟨157, true, (34637/250000)⟩⟩, ⟨.polynomial 47, [53, 1, 14, 64, 6, 63, 40], ⟨79, true, (61757/500000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (61757/500000)⟩, ⟨157, true, (34637/250000)⟩, ⟨37, true, (30027/125000)⟩, ⟨147, true, (147497/1000000)⟩, ⟨149, true, (89227/500000)⟩, ⟨127, true, (74463/500000)⟩, ⟨13, true, (236183/1000000)⟩, ⟨359, true, (260087/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [37, 57, 39, 6, 65, 36, 41], ⟨27, true, (41663/250000)⟩⟩, ⟨.polynomial 60, [11, 17, 57, 37, 63, 18, 36], ⟨256, true, (67331/250000)⟩⟩, ⟨.polynomial 52, [12, 59, 34, 38, 41, 20, 43], ⟨247, true, (329531/1000000)⟩⟩, ⟨.polynomial 53, [1, 60, 33, 39, 42, 19, 44], ⟨267, true, (10539/40000)⟩⟩, ⟨.polynomial 35, [28, 40, 65, 21, 12, 61, 47], ⟨257, true, (187287/1000000)⟩⟩, ⟨.polynomial 14, [59, 64, 9, 63, 60, 21, 47], ⟨369, true, (43011/200000)⟩⟩, ⟨.polynomial 69, [17, 44, 60, 35, 61, 63, 32], ⟨149, true, (11299/62500)⟩⟩, ⟨.polynomial 15, [75, 63, 30, 69, 44, 66, 54], ⟨46, true, (36451/250000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (36451/250000)⟩, ⟨149, true, (11299/62500)⟩, ⟨369, true, (43011/200000)⟩, ⟨257, true, (187287/1000000)⟩, ⟨267, true, (10539/40000)⟩, ⟨247, true, (329531/1000000)⟩, ⟨256, true, (67331/250000)⟩, ⟨27, true, (41663/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [62, 67, 23, 64, 15, 20, 49], ⟨469, true, (68477/500000)⟩⟩, ⟨.polynomial 37, [63, 38, 24, 41, 16, 12, 50], ⟨479, true, (238461/1000000)⟩⟩, ⟨.polynomial 18, [30, 43, 28, 71, 46, 0, 56], ⟨379, true, (256701/1000000)⟩⟩, ⟨.polynomial 19, [10, 76, 6], ⟨25, true, (446939/1000000)⟩⟩, ⟨.polynomial 49, [14, 77, 46], ⟨35, true, (342839/500000)⟩⟩, ⟨.polynomial 21, [26, 75, 72], ⟨234, true, (226141/500000)⟩⟩, ⟨.polynomial 54, [11, 19, 17], ⟨124, true, (312977/500000)⟩⟩, ⟨.polynomial 38, [10, 20, 16], ⟨125, true, (474761/1000000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (474761/1000000)⟩, ⟨124, true, (312977/500000)⟩, ⟨234, true, (226141/500000)⟩, ⟨35, true, (342839/500000)⟩, ⟨25, true, (446939/1000000)⟩, ⟨379, true, (256701/1000000)⟩, ⟨479, true, (238461/1000000)⟩, ⟨469, true, (68477/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [21, 12, 69], ⟨126, true, (505401/1000000)⟩⟩, ⟨.polynomial 70, [76, 33, 29], ⟨134, true, (712047/1000000)⟩⟩, ⟨.polynomial 22, [77, 12, 9], ⟨349, true, (445009/1000000)⟩⟩, ⟨.polynomial 55, [53, 76, 20], ⟨135, true, (58401/100000)⟩⟩, ⟨.polynomial 39, [77, 9, 53], ⟨139, true, (481091/1000000)⟩⟩, ⟨.polynomial 71, [53, 49], ⟨145, true, (69161/500000)⟩⟩, ⟨.polynomial 23, [8], ⟨123, true, (226141/500000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (430839/500000)⟩⟩]
def state37 : List Endpoint := [⟨134, false, (430839/500000)⟩, ⟨123, true, (226141/500000)⟩, ⟨145, true, (69161/500000)⟩, ⟨139, true, (481091/1000000)⟩, ⟨135, true, (58401/100000)⟩, ⟨349, true, (445009/1000000)⟩, ⟨134, true, (712047/1000000)⟩, ⟨126, true, (505401/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨134, false, (430839/500000)⟩, ⟨123, true, (226141/500000)⟩, ⟨145, true, (69161/500000)⟩, ⟨139, true, (481091/1000000)⟩, ⟨135, true, (58401/100000)⟩, ⟨349, true, (445009/1000000)⟩, ⟨134, true, (712047/1000000)⟩, ⟨126, true, (505401/1000000)⟩, ⟨125, true, (474761/1000000)⟩, ⟨124, true, (312977/500000)⟩, ⟨234, true, (226141/500000)⟩, ⟨35, true, (342839/500000)⟩, ⟨25, true, (446939/1000000)⟩, ⟨379, true, (256701/1000000)⟩, ⟨46, true, (36451/250000)⟩, ⟨149, true, (11299/62500)⟩, ⟨369, true, (43011/200000)⟩, ⟨257, true, (187287/1000000)⟩, ⟨267, true, (10539/40000)⟩, ⟨247, true, (329531/1000000)⟩, ⟨27, true, (41663/250000)⟩, ⟨79, true, (61757/500000)⟩, ⟨157, true, (34637/250000)⟩, ⟨37, true, (30027/125000)⟩, ⟨147, true, (147497/1000000)⟩, ⟨127, true, (74463/500000)⟩, ⟨13, true, (236183/1000000)⟩, ⟨359, true, (260087/1000000)⟩, ⟨259, true, (29431/125000)⟩, ⟨59, true, (75971/500000)⟩, ⟨236, true, (133141/500000)⟩, ⟨235, true, (13401/31250)⟩, ⟨136, true, (436149/1000000)⟩, ⟨45, true, (191139/500000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 37, 38, 40, 46, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [6], ⟨145, false, (287953/1000000)⟩⟩, ⟨.polynomial 25, [5], ⟨345, false, (41599/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [46, 54, 23, 22, 13, 33, 29], ⟨357, true, (187263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 0, 59, 26, 57, 6, 49], ⟨179, true, (67089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [45, 17, 25, 27, 37, 55, 51], ⟨457, true, (52211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 55, 58, 35, 25, 28, 62], ⟨67, true, (62061/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 56, 59, 36, 7, 6], ⟨136, false, (277553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [47, 57, 60, 37, 16, 13], ⟨146, true, (188539/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (188539/1000000)⟩, ⟨136, false, (277553/500000)⟩, ⟨67, true, (62061/500000)⟩, ⟨457, true, (52211/250000)⟩, ⟨179, true, (67089/500000)⟩, ⟨357, true, (187263/500000)⟩, ⟨345, false, (41599/100000)⟩, ⟨145, false, (287953/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 58, 61, 38, 16, 12, 10], ⟨156, true, (62133/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 59, 62, 39, 26, 6, 4], ⟨567, true, (6949/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [50, 60, 63, 40, 38, 37, 57], ⟨569, true, (17077/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [49, 7, 63, 36, 21, 17, 16], ⟨347, true, (490887/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 8, 64, 37, 42, 44, 28], ⟨367, true, (263821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [13, 5, 45, 63, 23, 14], ⟨236, true, (138871/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [14, 38, 62, 2, 14], ⟨147, false, (277791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [50, 37, 63, 12, 13, 14], ⟨457, false, (18489/62500)⟩⟩]
def state39 : List Endpoint := [⟨457, false, (18489/62500)⟩, ⟨147, false, (277791/1000000)⟩, ⟨236, true, (138871/500000)⟩, ⟨367, true, (263821/1000000)⟩, ⟨347, true, (490887/1000000)⟩, ⟨569, true, (17077/125000)⟩, ⟨567, true, (6949/31250)⟩, ⟨156, true, (62133/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [9, 61, 3, 64, 26, 55, 69], ⟨247, false, (491453/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 62, 4, 65, 18, 24], ⟨127, true, (32089/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [11, 63, 5, 66, 11], ⟨367, false, (184553/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 64, 6, 67, 25, 11], ⟨147, true, (943/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 65, 7, 68, 24, 11], ⟨157, true, (3487/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 66, 8, 69, 48, 67, 10], ⟨579, true, (1283/10000)⟩⟩, ⟨.polynomial 64, [45, 78, 19], ⟨35, true, (353871/500000)⟩⟩, ⟨.polynomial 26, [80, 79, 18], ⟨45, true, (98711/250000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (98711/250000)⟩, ⟨35, true, (353871/500000)⟩, ⟨579, true, (1283/10000)⟩, ⟨157, true, (3487/25000)⟩, ⟨147, true, (943/6250)⟩, ⟨367, false, (184553/500000)⟩, ⟨127, true, (32089/200000)⟩, ⟨247, false, (491453/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [80, 18, 14], ⟨56, true, (43949/100000)⟩⟩, ⟨.polynomial 65, [80, 19, 70], ⟨16, true, (155061/500000)⟩⟩, ⟨.polynomial 27, [12, 79, 76], ⟨234, true, (231871/500000)⟩⟩, ⟨.polynomial 56, [46, 9, 7], ⟨124, true, (80107/125000)⟩⟩, ⟨.polynomial 42, [45, 10, 7], ⟨125, true, (121803/250000)⟩⟩, ⟨.polynomial 57, [11, 47, 74], ⟨126, true, (12923/25000)⟩⟩, ⟨.polynomial 66, [18, 78, 10], ⟨134, true, (734767/1000000)⟩⟩, ⟨.polynomial 50, [28, 79, 10], ⟨135, true, (303503/500000)⟩⟩]
def state41 : List Endpoint := [⟨135, true, (303503/500000)⟩, ⟨134, true, (734767/1000000)⟩, ⟨126, true, (12923/25000)⟩, ⟨125, true, (121803/250000)⟩, ⟨124, true, (80107/125000)⟩, ⟨234, true, (231871/500000)⟩, ⟨16, true, (155061/500000)⟩, ⟨56, true, (43949/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨135, true, (303503/500000)⟩, ⟨134, true, (734767/1000000)⟩, ⟨126, true, (12923/25000)⟩, ⟨125, true, (121803/250000)⟩, ⟨124, true, (80107/125000)⟩, ⟨234, true, (231871/500000)⟩, ⟨16, true, (155061/500000)⟩, ⟨56, true, (43949/100000)⟩, ⟨45, true, (98711/250000)⟩, ⟨35, true, (353871/500000)⟩, ⟨579, true, (1283/10000)⟩, ⟨367, false, (184553/500000)⟩, ⟨247, false, (491453/1000000)⟩, ⟨457, false, (18489/62500)⟩, ⟨147, false, (277791/1000000)⟩, ⟨367, true, (263821/1000000)⟩, ⟨347, true, (490887/1000000)⟩, ⟨567, true, (6949/31250)⟩, ⟨136, false, (277553/500000)⟩, ⟨67, true, (62061/500000)⟩, ⟨179, true, (67089/500000)⟩, ⟨357, true, (187263/500000)⟩, ⟨145, false, (287953/1000000)⟩, ⟨134, false, (430839/500000)⟩, ⟨123, true, (226141/500000)⟩, ⟨25, true, (446939/1000000)⟩, ⟨379, true, (256701/1000000)⟩, ⟨46, true, (36451/250000)⟩, ⟨149, true, (11299/62500)⟩, ⟨27, true, (41663/250000)⟩, ⟨13, true, (236183/1000000)⟩, ⟨359, true, (260087/1000000)⟩, ⟨59, true, (75971/500000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 22, 25, 26, 28, 29, 31, 32, 33, 44, 45, 46, 47, 52, 58, 59, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [47, 15, 44], ⟨136, true, (449821/1000000)⟩⟩, ⟨.polynomial 29, [48, 27, 21], ⟨139, true, (483879/1000000)⟩⟩, ⟨.polynomial 73, [11, 55, 32, 34, 42], ⟨15, true, (4847/40000)⟩⟩, ⟨.polynomial 30, [8, 3, 27, 53, 26], ⟨235, true, (118281/250000)⟩⟩, ⟨.polynomial 31, [9, 3, 28, 53, 27], ⟨236, true, (290901/1000000)⟩⟩, ⟨.polynomial 74, [10, 52, 29, 21, 28], ⟨237, true, (30771/100000)⟩⟩, ⟨.polynomial 75, [56, 4, 7, 37, 40], ⟨349, true, (56537/125000)⟩⟩, ⟨.polynomial 4, [11, 56, 59, 8, 46], ⟨146, true, (2423/12500)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (2423/12500)⟩, ⟨349, true, (56537/125000)⟩, ⟨237, true, (30771/100000)⟩, ⟨236, true, (290901/1000000)⟩, ⟨235, true, (118281/250000)⟩, ⟨15, true, (4847/40000)⟩, ⟨139, true, (483879/1000000)⟩, ⟨136, true, (449821/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [58, 36, 9, 54, 44], ⟨145, true, (28767/200000)⟩⟩, ⟨.polynomial 44, [34, 59, 17, 5, 51], ⟨245, true, (1777/5000)⟩⟩, ⟨.polynomial 67, [18, 55, 7, 56, 32], ⟨59, true, (83329/500000)⟩⟩, ⟨.polynomial 5, [1, 56, 14, 57, 33], ⟨259, true, (272137/1000000)⟩⟩, ⟨.polynomial 6, [62, 57, 12, 58, 34], ⟨359, true, (35769/125000)⟩⟩, ⟨.polynomial 68, [69, 12, 19, 37, 46], ⟨13, true, (252043/1000000)⟩⟩, ⟨.polynomial 58, [38, 58, 16, 61, 32], ⟨127, true, (1299/8000)⟩⟩, ⟨.polynomial 8, [16, 60, 13, 6, 49], ⟨149, true, (95653/500000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (95653/500000)⟩, ⟨127, true, (1299/8000)⟩, ⟨13, true, (252043/1000000)⟩, ⟨359, true, (35769/125000)⟩, ⟨259, true, (272137/1000000)⟩, ⟨59, true, (83329/500000)⟩, ⟨245, true, (1777/5000)⟩, ⟨145, true, (28767/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 9, [17, 60, 63, 8, 34], ⟨147, true, (77787/500000)⟩⟩, ⟨.polynomial 76, [44, 65, 24, 66, 58], ⟨456, true, (48001/500000)⟩⟩, ⟨.polynomial 46, [73, 39, 72, 34, 31], ⟨37, true, (54413/200000)⟩⟩, ⟨.polynomial 77, [0, 63, 38, 66, 30], ⟨17, true, (99823/1000000)⟩⟩, ⟨.polynomial 59, [41, 64, 67, 37, 31], ⟨157, true, (150393/1000000)⟩⟩, ⟨.polynomial 78, [26, 18, 22, 46, 45, 29, 63], ⟨124, true, (321263/500000)⟩⟩, ⟨.polynomial 79, [38, 11, 48, 30, 15, 76, 64], ⟨479, true, (256967/1000000)⟩⟩, ⟨.polynomial 47, [68, 4, 21, 77, 10, 3, 57], ⟨79, true, (1097/8000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (1097/8000)⟩, ⟨479, true, (256967/1000000)⟩, ⟨124, true, (321263/500000)⟩, ⟨157, true, (150393/1000000)⟩, ⟨17, true, (99823/1000000)⟩, ⟨37, true, (54413/200000)⟩, ⟨456, true, (48001/500000)⟩, ⟨147, true, (77787/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 80, [69, 29, 22, 14, 11, 2, 58], ⟨249, true, (27667/50000)⟩⟩, ⟨.polynomial 81, [34, 76, 12, 54, 14, 19, 65], ⟨257, true, (39267/200000)⟩⟩, ⟨.polynomial 13, [34, 77, 80, 1, 81, 14, 69], ⟨457, true, (214949/1000000)⟩⟩, ⟨.polynomial 48, [52, 74, 1, 13, 81, 51, 61], ⟨27, true, (184621/1000000)⟩⟩, ⟨.polynomial 60, [18, 27, 10, 52, 80, 28, 51], ⟨256, true, (37679/125000)⟩⟩, ⟨.polynomial 52, [19, 76, 2, 53, 3, 30, 63], ⟨247, true, (380763/1000000)⟩⟩, ⟨.polynomial 82, [20, 28, 76, 54, 18, 31, 64], ⟨249, true, (143547/250000)⟩⟩, ⟨.polynomial 83, [8, 55, 82, 32, 0, 78, 43], ⟨139, true, (96837/200000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (96837/200000)⟩, ⟨249, true, (143547/250000)⟩, ⟨247, true, (380763/1000000)⟩, ⟨256, true, (37679/125000)⟩, ⟨27, true, (184621/1000000)⟩, ⟨457, true, (214949/1000000)⟩, ⟨257, true, (39267/200000)⟩, ⟨249, true, (27667/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨139, true, (96837/200000)⟩, ⟨247, true, (380763/1000000)⟩, ⟨256, true, (37679/125000)⟩, ⟨27, true, (184621/1000000)⟩, ⟨457, true, (214949/1000000)⟩, ⟨257, true, (39267/200000)⟩, ⟨79, true, (1097/8000)⟩, ⟨157, true, (150393/1000000)⟩, ⟨37, true, (54413/200000)⟩, ⟨456, true, (48001/500000)⟩, ⟨147, true, (77787/500000)⟩, ⟨149, true, (95653/500000)⟩, ⟨127, true, (1299/8000)⟩, ⟨13, true, (252043/1000000)⟩, ⟨359, true, (35769/125000)⟩, ⟨259, true, (272137/1000000)⟩, ⟨59, true, (83329/500000)⟩, ⟨146, true, (2423/12500)⟩, ⟨236, true, (290901/1000000)⟩, ⟨235, true, (118281/250000)⟩, ⟨136, true, (449821/1000000)⟩, ⟨135, true, (303503/500000)⟩, ⟨134, true, (734767/1000000)⟩, ⟨234, true, (231871/500000)⟩, ⟨579, true, (1283/10000)⟩, ⟨147, false, (277791/1000000)⟩, ⟨347, true, (490887/1000000)⟩, ⟨567, true, (6949/31250)⟩, ⟨179, true, (67089/500000)⟩, ⟨357, true, (187263/500000)⟩, ⟨145, false, (287953/1000000)⟩, ⟨123, true, (226141/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 31, 32, 33, 37, 42, 46, 48, 49, 52, 53, 54, 56, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [2, 43, 27, 31, 5, 20, 32], ⟨267, true, (150431/500000)⟩⟩, ⟨.polynomial 35, [25, 32, 47, 22, 16, 44, 34], ⟨257, true, (202591/1000000)⟩⟩, ⟨.polynomial 14, [43, 47, 13, 46, 44, 22, 32], ⟨369, true, (2371/10000)⟩⟩, ⟨.polynomial 36, [44, 48, 3, 12, 17, 20, 35], ⟨469, true, (153397/1000000)⟩⟩, ⟨.polynomial 37, [45, 30, 4, 8, 18, 14, 36], ⟨479, true, (269411/1000000)⟩⟩, ⟨.polynomial 18, [28, 33, 27, 51, 36, 0, 40], ⟨379, true, (287973/1000000)⟩⟩, ⟨.polynomial 19, [9, 55, 4], ⟨25, true, (120053/250000)⟩⟩, ⟨.polynomial 49, [15, 56, 36], ⟨35, true, (739591/1000000)⟩⟩]
def state46 : List Endpoint := [⟨35, true, (739591/1000000)⟩, ⟨25, true, (120053/250000)⟩, ⟨379, true, (287973/1000000)⟩, ⟨479, true, (269411/1000000)⟩, ⟨469, true, (153397/1000000)⟩, ⟨369, true, (2371/10000)⟩, ⟨257, true, (202591/1000000)⟩, ⟨267, true, (150431/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [58, 57, 12], ⟨45, true, (400949/1000000)⟩⟩, ⟨.polynomial 21, [27, 56, 54], ⟨234, true, (476901/1000000)⟩⟩, ⟨.polynomial 54, [11, 22, 20], ⟨124, true, (87339/125000)⟩⟩, ⟨.polynomial 38, [9, 23, 18], ⟨125, true, (515359/1000000)⟩⟩, ⟨.polynomial 62, [24, 11, 52], ⟨126, true, (556237/1000000)⟩⟩, ⟨.polynomial 84, [58, 57, 22], ⟨345, true, (141001/500000)⟩⟩, ⟨.polynomial 85, [40, 57, 24], ⟨134, true, (739461/1000000)⟩⟩, ⟨.polynomial 22, [60, 12, 11], ⟨349, true, (483497/1000000)⟩⟩]
def state47 : List Endpoint := [⟨349, true, (483497/1000000)⟩, ⟨134, true, (739461/1000000)⟩, ⟨345, true, (141001/500000)⟩, ⟨126, true, (556237/1000000)⟩, ⟨125, true, (515359/1000000)⟩, ⟨124, true, (87339/125000)⟩, ⟨234, true, (476901/1000000)⟩, ⟨45, true, (400949/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [45, 59, 23], ⟨135, true, (617919/1000000)⟩⟩, ⟨.polynomial 39, [60, 11, 45], ⟨139, true, (515151/1000000)⟩⟩, ⟨.polynomial 71, [22, 43], ⟨145, true, (7829/50000)⟩⟩, ⟨.polynomial 23, [9], ⟨123, true, (476901/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨134, false, (42171/50000)⟩⟩, ⟨.polynomial 24, [6], ⟨145, false, (260539/1000000)⟩⟩, ⟨.polynomial 25, [8], ⟨135, false, (358999/500000)⟩⟩, ⟨.polynomial 25, [6], ⟨345, false, (382081/1000000)⟩⟩]
def state48 : List Endpoint := [⟨345, false, (382081/1000000)⟩, ⟨135, false, (358999/500000)⟩, ⟨145, false, (260539/1000000)⟩, ⟨134, false, (42171/50000)⟩, ⟨123, true, (476901/1000000)⟩, ⟨145, true, (7829/50000)⟩, ⟨139, true, (515151/1000000)⟩, ⟨135, true, (617919/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [63, 70, 30, 27, 16, 43, 38], ⟨357, true, (414581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 0, 74, 33, 63], ⟨37, false, (184457/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 1, 75, 34, 74, 8, 67], ⟨179, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 21, 33, 35, 18, 13, 69], ⟨457, true, (45907/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [64, 73, 75, 46, 8, 7], ⟨136, false, (21541/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [65, 74, 76, 47, 18, 14], ⟨146, true, (101327/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 75, 77, 48, 18, 13, 11], ⟨156, true, (272143/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [65, 4, 77, 43, 21, 16, 15], ⟨347, true, (16319/31250)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (16319/31250)⟩, ⟨156, true, (272143/1000000)⟩, ⟨146, true, (101327/500000)⟩, ⟨136, false, (21541/40000)⟩, ⟨457, true, (45907/200000)⟩, ⟨179, true, (2153/15625)⟩, ⟨37, false, (184457/500000)⟩, ⟨357, true, (414581/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (16319/31250)⟩, ⟨156, true, (272143/1000000)⟩, ⟨146, true, (101327/500000)⟩, ⟨136, false, (21541/40000)⟩, ⟨457, true, (45907/200000)⟩, ⟨179, true, (2153/15625)⟩, ⟨37, false, (184457/500000)⟩, ⟨357, true, (414581/1000000)⟩, ⟨345, false, (382081/1000000)⟩, ⟨135, false, (358999/500000)⟩, ⟨145, false, (260539/1000000)⟩, ⟨134, false, (42171/50000)⟩, ⟨123, true, (476901/1000000)⟩, ⟨135, true, (617919/1000000)⟩, ⟨345, true, (141001/500000)⟩, ⟨126, true, (556237/1000000)⟩, ⟨234, true, (476901/1000000)⟩, ⟨25, true, (120053/250000)⟩, ⟨379, true, (287973/1000000)⟩, ⟨469, true, (153397/1000000)⟩, ⟨369, true, (2371/10000)⟩, ⟨257, true, (202591/1000000)⟩, ⟨247, true, (380763/1000000)⟩, ⟨157, true, (150393/1000000)⟩, ⟨37, true, (54413/200000)⟩, ⟨147, true, (77787/500000)⟩, ⟨127, true, (1299/8000)⟩, ⟨13, true, (252043/1000000)⟩, ⟨59, true, (83329/500000)⟩, ⟨236, true, (290901/1000000)⟩, ⟨136, true, (449821/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 22, 25, 26, 28, 29, 30, 33, 39, 40, 42, 44, 45, 48, 50, 52, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [31, 5, 42, 26, 29, 30, 20], ⟨367, true, (142721/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [32, 6, 43, 27, 44, 3, 20], ⟨467, true, (64279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [13, 4, 32, 43, 18, 14], ⟨236, true, (306931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 28, 42, 3, 14], ⟨347, false, (297423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, false⟩, [0, 2, 3, 45, 18, 8], ⟨456, true, (1513/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [14, 28, 44, 12, 13, 15], ⟨457, false, (65603/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [9, 42, 5, 45, 22, 38, 49], ⟨247, false, (237673/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 43, 6, 46, 19, 22], ⟨127, true, (11151/62500)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (11151/62500)⟩, ⟨247, false, (237673/500000)⟩, ⟨457, false, (65603/250000)⟩, ⟨456, true, (1513/15625)⟩, ⟨347, false, (297423/500000)⟩, ⟨236, true, (306931/1000000)⟩, ⟨467, true, (64279/500000)⟩, ⟨367, true, (142721/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [11, 44, 7, 47, 17, 48], ⟨357, false, (9079/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 45, 8, 48, 22, 10], ⟨157, true, (38427/250000)⟩⟩, ⟨.polynomial 64, [34, 55, 17], ⟨35, true, (389823/500000)⟩⟩, ⟨.polynomial 26, [57, 56, 15], ⟨45, true, (83107/200000)⟩⟩, ⟨.polynomial 27, [9, 55, 53], ⟨234, true, (492931/1000000)⟩⟩, ⟨.polynomial 42, [34, 5, 3], ⟨125, true, (106943/200000)⟩⟩, ⟨.polynomial 86, [55, 54, 9], ⟨345, true, (17677/62500)⟩⟩, ⟨.polynomial 50, [22, 54, 5], ⟨135, true, (661289/1000000)⟩⟩]
def state51 : List Endpoint := [⟨135, true, (661289/1000000)⟩, ⟨345, true, (17677/62500)⟩, ⟨125, true, (106943/200000)⟩, ⟨234, true, (492931/1000000)⟩, ⟨45, true, (83107/200000)⟩, ⟨35, true, (389823/500000)⟩, ⟨157, true, (38427/250000)⟩, ⟨357, false, (9079/20000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 73, [5, 60, 43, 44, 49], ⟨15, true, (8527/62500)⟩⟩, ⟨.polynomial 30, [4, 1, 29, 2, 28], ⟨235, true, (546409/1000000)⟩⟩, ⟨.polynomial 74, [5, 57, 30, 18, 29], ⟨237, true, (349629/1000000)⟩⟩, ⟨.polynomial 44, [36, 4, 7, 1, 53], ⟨245, true, (414003/1000000)⟩⟩, ⟨.polynomial 67, [8, 57, 3, 58, 30], ⟨59, true, (7881/40000)⟩⟩, ⟨.polynomial 5, [1, 58, 7, 59, 31], ⟨259, true, (338647/1000000)⟩⟩, ⟨.polynomial 6, [7, 59, 6, 60, 32], ⟨359, true, (168503/500000)⟩⟩, ⟨.polynomial 87, [27, 60, 61, 13, 33], ⟨579, true, (136799/1000000)⟩⟩]
def state52 : List Endpoint := [⟨579, true, (136799/1000000)⟩, ⟨359, true, (168503/500000)⟩, ⟨259, true, (338647/1000000)⟩, ⟨59, true, (7881/40000)⟩, ⟨245, true, (414003/1000000)⟩, ⟨237, true, (349629/1000000)⟩, ⟨235, true, (546409/1000000)⟩, ⟨15, true, (8527/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨579, true, (136799/1000000)⟩, ⟨359, true, (168503/500000)⟩, ⟨259, true, (338647/1000000)⟩, ⟨59, true, (7881/40000)⟩, ⟨237, true, (349629/1000000)⟩, ⟨235, true, (546409/1000000)⟩, ⟨345, true, (17677/62500)⟩, ⟨234, true, (492931/1000000)⟩, ⟨45, true, (83107/200000)⟩, ⟨357, false, (9079/20000)⟩, ⟨247, false, (237673/500000)⟩, ⟨457, false, (65603/250000)⟩, ⟨347, true, (16319/31250)⟩, ⟨37, false, (184457/500000)⟩, ⟨357, true, (414581/1000000)⟩, ⟨379, true, (287973/1000000)⟩, ⟨257, true, (202591/1000000)⟩, ⟨247, true, (380763/1000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨29, false, (725976797851/1375000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 6, 9, 11, 12, 15, 17, 18, 24, 30, 31, 42, 45, 46, 57, 59, 66, 69, 70] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 88, [22, 16, 21, 17, 11], ⟨27, true, (206743/1000000)⟩⟩, ⟨.polynomial 46, [23, 15, 22, 13, 12], ⟨37, true, (166001/500000)⟩⟩, ⟨.polynomial 46, [24, 16, 23, 14, 15], ⟨457, true, (59039/250000)⟩⟩, ⟨.polynomial 89, [1, 3, 24, 18, 12], ⟨79, true, (79523/500000)⟩⟩, ⟨.polynomial 90, [8, 1, 20, 16, 13], ⟨247, true, (414939/1000000)⟩⟩, ⟨.polynomial 90, [15, 14, 9, 2, 17], ⟨257, false, (255103/1000000)⟩⟩, ⟨.polynomial 91, [10, 6, 26, 20, 0], ⟨379, true, (338627/1000000)⟩⟩, ⟨.polynomial 92, [10, 0, 3, 8, 25], ⟨579, true, (143349/1000000)⟩⟩]
def state53 : List Endpoint := [⟨579, true, (143349/1000000)⟩, ⟨379, true, (338627/1000000)⟩, ⟨257, false, (255103/1000000)⟩, ⟨247, true, (414939/1000000)⟩, ⟨79, true, (79523/500000)⟩, ⟨457, true, (59039/250000)⟩, ⟨37, true, (166001/500000)⟩, ⟨27, true, (206743/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 93, [15, 29, 14, 7, 13, 30, 21], ⟨245, true, (42051/100000)⟩⟩, ⟨.polynomial 94, [1, 16, 2, 0, 10, 4, 18], ⟨249, true, (155477/200000)⟩⟩, ⟨.polynomial 13, [21, 29, 31, 0, 32, 12, 30], ⟨45, false, (23359/62500)⟩⟩]
def state54 : List Endpoint := [⟨45, false, (23359/62500)⟩, ⟨249, true, (155477/200000)⟩, ⟨245, true, (42051/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  exact false_of_endpoints (index := areaIndex (0,4,5))
    (l := 19) (u := 0) (low := (83107/200000)) (high := (23359/62500))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmpmm
