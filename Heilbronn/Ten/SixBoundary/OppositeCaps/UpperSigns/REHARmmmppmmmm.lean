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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmmm

/-! The scalar contradiction of the RE/HA route Rmmmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmmm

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

def facts : List SFact := [Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (1,6,8) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13477774622007/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((24867983/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((126669191/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-52088461499/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-28060647059627/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((5639507410621/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-648668511/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6089191910621/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (1,6,8) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨3, .hull 4, .central false, .hull 2, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,8) true) :: (Bracket.fact (6,9,3) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 3, .central false, .hull 2, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨145, false, (23253/50000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨34, true, (2154443714041/6275000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (763275273/7875125000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1212947/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1212947/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23253/50000))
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
    cap_seed hs (3,4,9) true (26011782507/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011782507/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11633871201/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11633871201/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13366128799/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13366128799/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (215608054259/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-215608054259/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (6706523/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-6706523/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (2154443714041/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2154443714041/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (763275273/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-763275273/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,6,8⟩
def clause : Clause := [[(-1,[245, 568]), (1,[256, 458]), (-1,[258, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 1 7 9
def clause : Clause := [[(-1,[127, 359]), (-1,[179, 235]), (-1,[279, 135]), (1,[129, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (-1,[568, 134]), (-1,[468, 135]), (1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (-1,[568, 347]), (-1,[468, 357]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 5 6 8
def clause : Clause := [[(-1,[456, 389]), (-1,[568, 349]), (-1,[468, 359]), (1,[458, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [[(1,[256, 148]), (-1,[568, 124]), (-1,[268, 145]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (-1,[46, 258]), (1,[26, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 8 0 2 7 9
def clause : Clause := [[(-1,[27, 589]), (-1,[279, 58]), (-1,[79, 258]), (1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 8 2 4 6 7
def clause : Clause := [[(-1,[246, 578]), (-1,[467, 258]), (1,[267, 458]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(-1,[34, 568]), (1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 3 4 5 7
def clause : Clause := [[(1,[345, 678]), (-1,[457, 368]), (-1,[357, 468]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (6,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (1,0,2,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 4 5 1 9
def clause : Clause := [[(1,[145, 689]), (-1,[159, 468]), (-1,[149, 568]), (-1,[459, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,5,8)
def clause : Clause := [[(1,[345]), (-1,[358]), (1,[348]), (-1,[458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.supportPent (1,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 4 2 5 6 8
def clause : Clause := [[(1,[256, 48]), (-1,[568, 24]), (-1,[268, 45]), (-1,[258, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(-1,[134, 568]), (1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C98.terms (by simpa [C98.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 64, 50], ⟨24, true, (141461/500000)⟩⟩, ⟨.polynomial 0, [19, 65, 51], ⟨26, false, (63/125)⟩⟩, ⟨.polynomial 1, [11, 52, 29], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [4, 33, 25], ⟨468, false, (200597/1000000)⟩⟩, ⟨.polynomial 3, [77, 55, 76, 60, 22], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [78, 41, 73, 58, 19], ⟨235, true, (10453/100000)⟩⟩, ⟨.polynomial 5, [1, 45, 59, 48, 10], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [2, 46, 60, 49, 18], ⟨138, true, (112739/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (10453/100000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨126, false, (138099/200000)⟩, ⟨26, false, (63/125)⟩, ⟨24, true, (141461/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [73, 58, 72, 59, 26], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [2, 38, 61, 48, 16], ⟨248, true, (120409/1000000)⟩⟩, ⟨.polynomial 8, [78, 39, 76, 46, 17], ⟨58, true, (376143/1000000)⟩⟩, ⟨.polynomial 9, [5, 40, 63, 47, 18], ⟨258, true, (118427/1000000)⟩⟩, ⟨.polynomial 10, [64, 35, 59, 40, 14], ⟨259, true, (124503/1000000)⟩⟩, ⟨.polynomial 11, [65, 35, 1, 43, 14], ⟨256, true, (19121/200000)⟩⟩, ⟨.polynomial 12, [51, 43, 50, 45, 21], ⟨158, true, (43153/125000)⟩⟩, ⟨.polynomial 13, [58, 38, 52, 43, 17], ⟨359, true, (40677/250000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (40677/250000)⟩, ⟨158, true, (43153/125000)⟩, ⟨256, true, (19121/200000)⟩, ⟨259, true, (124503/1000000)⟩, ⟨258, true, (118427/1000000)⟩, ⟨58, true, (376143/1000000)⟩, ⟨248, true, (120409/1000000)⟩, ⟨146, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [45, 39, 44, 1, 18], ⟨589, true, (31207/250000)⟩⟩, ⟨.polynomial 15, [89, 59, 82, 12, 26], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 16, [69, 38, 64, 9, 15], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 17, [49, 86, 41, 88, 44, 87, 20], ⟨36, true, (233517/1000000)⟩⟩, ⟨.polynomial 18, [49, 75, 56, 70, 59, 6, 27], ⟨268, true, (93449/1000000)⟩⟩, ⟨.polynomial 19, [58, 65, 44, 75, 5, 67, 24], ⟨257, true, (4261/40000)⟩⟩, ⟨.polynomial 20, [88, 66, 84, 70, 85, 9, 38], ⟨457, true, (4411/40000)⟩⟩, ⟨.polynomial 21, [69, 7, 42, 17, 67, 60, 31], ⟨357, true, (32391/250000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (32391/250000)⟩, ⟨457, true, (4411/40000)⟩, ⟨257, true, (4261/40000)⟩, ⟨268, true, (93449/1000000)⟩, ⟨36, true, (233517/1000000)⟩, ⟨147, true, (22227/200000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨589, true, (31207/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [76, 16, 53, 19, 14, 61, 30], ⟨258, true, (71549/500000)⟩⟩, ⟨.polynomial 23, [55, 17, 47, 67, 50, 62, 26], ⟨136, true, (80671/250000)⟩⟩, ⟨.polynomial 24, [56, 59, 48, 66, 51, 2, 27], ⟨367, true, (7541/62500)⟩⟩, ⟨.polynomial 25, [57, 59, 49, 65, 52, 11, 28], ⟨369, true, (128629/1000000)⟩⟩, ⟨.polynomial 26, [50, 79, 7, 59, 3, 19, 28], ⟨256, true, (31491/250000)⟩⟩, ⟨.polynomial 27, [51, 71, 63, 60, 65, 20, 29], ⟨356, true, (23433/200000)⟩⟩, ⟨.polynomial 28, [29, 52, 80, 19, 94, 5, 31], ⟨26, true, (24121/125000)⟩⟩, ⟨.polynomial 29, [101, 14, 75, 20, 88, 6, 47], ⟨578, true, (20813/200000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (20813/200000)⟩, ⟨26, true, (24121/125000)⟩, ⟨356, true, (23433/200000)⟩, ⟨256, true, (31491/250000)⟩, ⟨369, true, (128629/1000000)⟩, ⟨367, true, (7541/62500)⟩, ⟨136, true, (80671/250000)⟩, ⟨258, true, (71549/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [25, 17, 83, 68, 27, 61, 38], ⟨258, true, (149873/1000000)⟩⟩, ⟨.polynomial 31, [83, 1, 59, 0, 82, 55, 34], ⟨267, true, (128203/1000000)⟩⟩, ⟨.polynomial 32, [103, 56, 100, 68, 102, 59, 41], ⟨68, true, (231167/1000000)⟩⟩, ⟨.polynomial 33, [66, 69, 72, 60, 77, 57, 42], ⟨168, true, (16889/62500)⟩⟩, ⟨.polynomial 34, [13, 70, 12, 61, 76, 58, 43], ⟨678, true, (12961/125000)⟩⟩, ⟨.polynomial 35, [36, 58, 89, 94, 103, 81, 54], ⟨479, true, (113341/1000000)⟩⟩, ⟨.polynomial 36, [31, 57, 80, 82, 33, 0, 47], ⟨379, true, (49397/500000)⟩⟩, ⟨.polynomial 37, [8, 103, 89], ⟨24, true, (47371/125000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (47371/125000)⟩, ⟨379, true, (49397/500000)⟩, ⟨479, true, (113341/1000000)⟩, ⟨678, true, (12961/125000)⟩, ⟨168, true, (16889/62500)⟩, ⟨68, true, (231167/1000000)⟩, ⟨267, true, (128203/1000000)⟩, ⟨258, true, (149873/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (47371/125000)⟩, ⟨379, true, (49397/500000)⟩, ⟨678, true, (12961/125000)⟩, ⟨168, true, (16889/62500)⟩, ⟨68, true, (231167/1000000)⟩, ⟨267, true, (128203/1000000)⟩, ⟨26, true, (24121/125000)⟩, ⟨356, true, (23433/200000)⟩, ⟨256, true, (31491/250000)⟩, ⟨369, true, (128629/1000000)⟩, ⟨367, true, (7541/62500)⟩, ⟨136, true, (80671/250000)⟩, ⟨457, true, (4411/40000)⟩, ⟨257, true, (4261/40000)⟩, ⟨36, true, (233517/1000000)⟩, ⟨147, true, (22227/200000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨359, true, (40677/250000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (10453/100000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 24, 31, 32, 33, 34, 36, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 77, 79, 81, 82, 84, 85, 86, 87, 90, 91, 93, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 110, 112, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [74, 69, 13], ⟨25, true, (11701/40000)⟩⟩, ⟨.polynomial 39, [15, 72, 56], ⟨34, true, (419517/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 14], ⟨45, true, (11851/40000)⟩⟩, ⟨.polynomial 41, [73, 70, 18], ⟨14, true, (59427/200000)⟩⟩, ⟨.polynomial 42, [75, 8, 49], ⟨48, true, (417167/1000000)⟩⟩, ⟨.polynomial 43, [66, 13, 54], ⟨245, true, (77991/250000)⟩⟩, ⟨.polynomial 44, [67, 11, 52], ⟨247, true, (314203/1000000)⟩⟩, ⟨.polynomial 45, [66, 12, 48], ⟨126, true, (314203/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (314203/1000000)⟩, ⟨247, true, (314203/1000000)⟩, ⟨245, true, (77991/250000)⟩, ⟨48, true, (417167/1000000)⟩, ⟨14, true, (59427/200000)⟩, ⟨45, true, (11851/40000)⟩, ⟨34, true, (419517/1000000)⟩, ⟨25, true, (11701/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [63, 15, 57], ⟨345, true, (60633/200000)⟩⟩, ⟨.polynomial 46, [39, 16, 58], ⟨346, false, (25519/100000)⟩⟩, ⟨.polynomial 47, [65, 20, 56], ⟨347, true, (9583/31250)⟩⟩, ⟨.polynomial 48, [29, 35, 56], ⟨168, false, (264423/500000)⟩⟩, ⟨.polynomial 49, [58, 57, 14], ⟨478, true, (36211/125000)⟩⟩, ⟨.polynomial 50, [13, 48], ⟨28, true, (4001/40000)⟩⟩, ⟨.polynomial 51, [9, 54], ⟨248, true, (135793/1000000)⟩⟩, ⟨.polynomial 52, [19, 38], ⟨268, true, (58639/500000)⟩⟩]
def state6 : List Endpoint := [⟨268, true, (58639/500000)⟩, ⟨248, true, (135793/1000000)⟩, ⟨28, true, (4001/40000)⟩, ⟨478, true, (36211/125000)⟩, ⟨168, false, (264423/500000)⟩, ⟨347, true, (9583/31250)⟩, ⟨346, false, (25519/100000)⟩, ⟨345, true, (60633/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [84, 4], ⟨18, true, (134769/1000000)⟩⟩, ⟨.polynomial 54, [13, 53], ⟨15, true, (1331/12500)⟩⟩, ⟨.polynomial 55, [12, 43], ⟨258, true, (194071/1000000)⟩⟩, ⟨.polynomial 56, [81, 43], ⟨128, true, (7327/40000)⟩⟩, ⟨.polynomial 57, [13, 53], ⟨257, true, (28149/250000)⟩⟩, ⟨.polynomial 58, [8, 46], ⟨578, true, (180213/1000000)⟩⟩, ⟨.polynomial 59, [42], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 60, [79], ⟨145, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨578, true, (180213/1000000)⟩, ⟨257, true, (28149/250000)⟩, ⟨128, true, (7327/40000)⟩, ⟨258, true, (194071/1000000)⟩, ⟨15, true, (1331/12500)⟩, ⟨18, true, (134769/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [15], ⟨135, false, (139367/200000)⟩⟩, ⟨.polynomial 62, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 63, [], ⟨348, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [67, 88, 98, 33, 103, 64], ⟨36, false, (598971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [68, 89, 99, 34, 2, 62], ⟨236, false, (515641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [69, 90, 100, 35, 104, 61], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [70, 91, 101, 36, 46, 7, 59], ⟨136, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [71, 92, 102, 37, 27, 93], ⟨146, true, (133587/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (139367/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,8, true⟩, [72, 93, 103, 38, 15, 12, 56], ⟨168, false, (126789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [72, 12, 102, 107, 99, 91, 76], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [72, 91, 98, 108, 31, 28, 81], ⟨457, true, (161223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [71, 0, 104, 105, 111, 55, 56], ⟨237, true, (19347/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 1, 105, 106, 22, 21, 17], ⟨278, true, (118417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [72, 82, 41, 108, 113, 57, 100], ⟨236, true, (48777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [71, 87, 46, 99, 77, 74], ⟨56, false, (585793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 7, 31, 100, 102, 93, 58], ⟨368, true, (47547/500000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (47547/500000)⟩, ⟨56, false, (585793/1000000)⟩, ⟨236, true, (48777/500000)⟩, ⟨278, true, (118417/1000000)⟩, ⟨237, true, (19347/200000)⟩, ⟨457, true, (161223/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨168, false, (126789/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 55, 99, 33, 103, 94, 59], ⟨378, true, (4003/40000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [11, 82, 46, 100, 103, 9], ⟨147, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [73, 8, 99, 101, 63, 95, 59], ⟨357, true, (91713/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [74, 9, 100, 102, 5, 54, 52], ⟨367, true, (2779/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [73, 2, 96, 33, 120, 44, 119], ⟨27, true, (61671/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [74, 3, 97, 34, 74], ⟨347, false, (330439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [75, 4, 98, 35, 76, 22], ⟨457, false, (180113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 5, 99, 36, 64, 94, 90], ⟨579, true, (102751/1000000)⟩⟩]
def state10 : List Endpoint := [⟨579, true, (102751/1000000)⟩, ⟨457, false, (180113/500000)⟩, ⟨347, false, (330439/500000)⟩, ⟨27, true, (61671/500000)⟩, ⟨367, true, (2779/20000)⟩, ⟨357, true, (91713/500000)⟩, ⟨147, true, (122617/1000000)⟩, ⟨378, true, (4003/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [2, 94, 4, 103, 101, 98, 92], ⟨156, true, (161563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [3, 95, 5, 104, 66, 96, 1], ⟨569, true, (104181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [25, 94, 102, 7, 10, 92, 53], ⟨678, true, (139929/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [20, 92, 7, 103, 80, 41], ⟨347, false, (129719/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 93, 8, 104, 108, 20], ⟨147, true, (62961/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [22, 94, 9, 105, 26, 77, 75], ⟨478, false, (592253/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [23, 95, 10, 106, 107, 5], ⟨157, true, (26483/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [24, 96, 11, 107, 72, 98, 5], ⟨579, true, (105307/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (105307/1000000)⟩, ⟨157, true, (26483/250000)⟩, ⟨478, false, (592253/1000000)⟩, ⟨147, true, (62961/500000)⟩, ⟨347, false, (129719/200000)⟩, ⟨678, true, (139929/1000000)⟩, ⟨569, true, (104181/1000000)⟩, ⟨156, true, (161563/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨579, true, (105307/1000000)⟩, ⟨157, true, (26483/250000)⟩, ⟨478, false, (592253/1000000)⟩, ⟨147, true, (62961/500000)⟩, ⟨347, false, (129719/200000)⟩, ⟨678, true, (139929/1000000)⟩, ⟨457, false, (180113/500000)⟩, ⟨27, true, (61671/500000)⟩, ⟨357, true, (91713/500000)⟩, ⟨378, true, (4003/40000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (585793/1000000)⟩, ⟨278, true, (118417/1000000)⟩, ⟨237, true, (19347/200000)⟩, ⟨457, true, (161223/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨168, false, (126789/250000)⟩, ⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (139367/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨578, true, (180213/1000000)⟩, ⟨257, true, (28149/250000)⟩, ⟨128, true, (7327/40000)⟩, ⟨258, true, (194071/1000000)⟩, ⟨15, true, (1331/12500)⟩, ⟨268, true, (58639/500000)⟩, ⟨28, true, (4001/40000)⟩, ⟨347, true, (9583/31250)⟩, ⟨345, true, (60633/200000)⟩, ⟨247, true, (314203/1000000)⟩, ⟨245, true, (77991/250000)⟩, ⟨34, true, (419517/1000000)⟩, ⟨25, true, (11701/40000)⟩, ⟨24, true, (47371/125000)⟩, ⟨379, true, (49397/500000)⟩, ⟨168, true, (16889/62500)⟩, ⟨356, true, (23433/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 9, 11, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 45, 47, 49, 50, 54, 55, 56, 57, 59, 63, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [47, 63, 65, 69, 39, 38, 32], ⟨26, true, (42687/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [48, 64, 66, 70, 38, 92, 91], ⟨36, true, (138863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [49, 65, 67, 71, 37, 29, 14], ⟨267, true, (32499/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [50, 66, 68, 72, 55, 77], ⟨346, false, (219091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [51, 67, 69, 73, 37, 12, 13], ⟨367, true, (169821/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [51, 46, 70, 22, 48, 30, 87], ⟨236, true, (25039/250000)⟩⟩, ⟨.polynomial 64, [87, 59], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 0, [6, 96, 87], ⟨24, true, (79887/200000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (79887/200000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (25039/250000)⟩, ⟨367, true, (169821/1000000)⟩, ⟨346, false, (219091/1000000)⟩, ⟨267, true, (32499/200000)⟩, ⟨36, true, (138863/500000)⟩, ⟨26, true, (42687/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [6, 97, 83], ⟨34, true, (231863/500000)⟩⟩, ⟨.polynomial 66, [97, 96, 23], ⟨45, true, (347223/1000000)⟩⟩, ⟨.polynomial 67, [98, 95, 13], ⟨14, true, (155961/500000)⟩⟩, ⟨.polynomial 68, [91, 8, 77], ⟨247, true, (69699/200000)⟩⟩, ⟨.polynomial 69, [90, 89, 27], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 70, [88, 8, 79], ⟨347, true, (355821/1000000)⟩⟩, ⟨.polynomial 71, [86, 9, 76], ⟨136, true, (355821/1000000)⟩⟩, ⟨.polynomial 72, [87, 55, 30], ⟨139, true, (309863/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (309863/1000000)⟩, ⟨136, true, (355821/1000000)⟩, ⟨347, true, (355821/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨247, true, (69699/200000)⟩, ⟨14, true, (155961/500000)⟩, ⟨45, true, (347223/1000000)⟩, ⟨34, true, (231863/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [33, 81, 57], ⟨148, true, (496811/1000000)⟩⟩, ⟨.polynomial 74, [83, 82, 22], ⟨478, true, (325929/1000000)⟩⟩, ⟨.polynomial 3, [111, 99, 110, 61, 79], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 5, [0, 93, 101, 95, 68], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 5, [1, 94, 102, 96, 76], ⟨138, true, (113021/1000000)⟩⟩, ⟨.polynomial 75, [2, 63, 15, 94, 39], ⟨235, true, (54163/500000)⟩⟩, ⟨.polynomial 76, [95, 32, 64, 1, 40], ⟨358, true, (52423/500000)⟩⟩, ⟨.polynomial 6, [12, 103, 112, 104, 84], ⟨146, true, (6779/50000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (6779/50000)⟩, ⟨358, true, (52423/500000)⟩, ⟨235, true, (54163/500000)⟩, ⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨478, true, (325929/1000000)⟩, ⟨148, true, (496811/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [115, 92, 14, 1, 76], ⟨58, true, (49827/125000)⟩⟩, ⟨.polynomial 77, [15, 89, 55, 92, 49], ⟨59, true, (13789/100000)⟩⟩, ⟨.polynomial 10, [62, 90, 105, 93, 50], ⟨259, true, (199239/1000000)⟩⟩, ⟨.polynomial 12, [100, 95, 4, 97, 79], ⟨158, true, (21773/62500)⟩⟩, ⟨.polynomial 13, [62, 92, 101, 95, 52], ⟨359, true, (63657/250000)⟩⟩, ⟨.polynomial 14, [97, 93, 96, 1, 53], ⟨589, true, (19067/100000)⟩⟩, ⟨.polynomial 78, [106, 94, 14, 100, 53], ⟨149, true, (147541/1000000)⟩⟩, ⟨.polynomial 79, [107, 93, 103, 7, 49], ⟨147, true, (63113/500000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (63113/500000)⟩, ⟨149, true, (147541/1000000)⟩, ⟨589, true, (19067/100000)⟩, ⟨359, true, (63657/250000)⟩, ⟨158, true, (21773/62500)⟩, ⟨259, true, (199239/1000000)⟩, ⟨59, true, (13789/100000)⟩, ⟨58, true, (49827/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [120, 58, 119, 14, 38], ⟨78, true, (130671/1000000)⟩⟩, ⟨.polynomial 81, [21, 7, 110, 23, 26, 120, 93], ⟨479, true, (84131/500000)⟩⟩, ⟨.polynomial 82, [98, 122, 3, 121, 101, 119, 58], ⟨79, true, (10137/100000)⟩⟩, ⟨.polynomial 19, [108, 112, 99, 48, 6, 113, 83], ⟨257, true, (59709/500000)⟩⟩, ⟨.polynomial 83, [100, 118, 20, 65, 7, 64, 59], ⟨289, true, (165643/1000000)⟩⟩, ⟨.polynomial 84, [118, 8, 6, 15, 24, 71, 60], ⟨249, true, (25551/62500)⟩⟩, ⟨.polynomial 85, [102, 113, 7, 80, 105, 23, 62], ⟨369, true, (96449/500000)⟩⟩, ⟨.polynomial 26, [102, 120, 70, 109, 68, 15, 85], ⟨256, true, (69947/500000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (69947/500000)⟩, ⟨369, true, (96449/500000)⟩, ⟨249, true, (25551/62500)⟩, ⟨289, true, (165643/1000000)⟩, ⟨257, true, (59709/500000)⟩, ⟨79, true, (10137/100000)⟩, ⟨479, true, (84131/500000)⟩, ⟨78, true, (130671/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨256, true, (69947/500000)⟩, ⟨369, true, (96449/500000)⟩, ⟨249, true, (25551/62500)⟩, ⟨289, true, (165643/1000000)⟩, ⟨257, true, (59709/500000)⟩, ⟨79, true, (10137/100000)⟩, ⟨479, true, (84131/500000)⟩, ⟨78, true, (130671/1000000)⟩, ⟨147, true, (63113/500000)⟩, ⟨149, true, (147541/1000000)⟩, ⟨589, true, (19067/100000)⟩, ⟨359, true, (63657/250000)⟩, ⟨259, true, (199239/1000000)⟩, ⟨58, true, (49827/125000)⟩, ⟨146, true, (6779/50000)⟩, ⟨358, true, (52423/500000)⟩, ⟨235, true, (54163/500000)⟩, ⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨148, true, (496811/1000000)⟩, ⟨139, true, (309863/1000000)⟩, ⟨347, true, (355821/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨247, true, (69699/200000)⟩, ⟨45, true, (347223/1000000)⟩, ⟨34, true, (231863/500000)⟩, ⟨24, true, (79887/200000)⟩, ⟨367, true, (169821/1000000)⟩, ⟨346, false, (219091/1000000)⟩, ⟨579, true, (105307/1000000)⟩, ⟨157, true, (26483/250000)⟩, ⟨478, false, (592253/1000000)⟩, ⟨347, false, (129719/200000)⟩, ⟨27, true, (61671/500000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (585793/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨168, false, (126789/250000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (139367/200000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (180213/1000000)⟩, ⟨128, true, (7327/40000)⟩, ⟨258, true, (194071/1000000)⟩, ⟨345, true, (60633/200000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 32, 35, 36, 40, 41, 42, 44, 47, 50, 51, 55, 56, 59, 60, 61, 62, 63, 64, 66, 68, 69, 74, 84, 85, 86, 87, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [64, 77, 35, 71, 15, 14, 51], ⟨356, true, (12019/100000)⟩⟩, ⟨.polynomial 86, [95, 67, 84, 91, 92, 82, 30], ⟨28, true, (11843/100000)⟩⟩, ⟨.polynomial 87, [67, 78, 23, 72, 13, 16, 45], ⟨469, true, (25827/250000)⟩⟩, ⟨.polynomial 28, [30, 67, 84, 16, 93, 50, 55], ⟨26, true, (47733/200000)⟩⟩, ⟨.polynomial 31, [85, 49, 71, 51, 28, 68, 56], ⟨267, true, (10867/62500)⟩⟩, ⟨.polynomial 32, [31, 69, 30, 40, 97, 71, 60], ⟨68, true, (270423/1000000)⟩⟩, ⟨.polynomial 33, [77, 41, 80, 72, 83, 70, 61], ⟨168, true, (270779/1000000)⟩⟩, ⟨.polynomial 88, [72, 73, 16, 71, 75, 0, 51], ⟨689, true, (155401/1000000)⟩⟩]
def state17 : List Endpoint := [⟨689, true, (155401/1000000)⟩, ⟨168, true, (270779/1000000)⟩, ⟨68, true, (270423/1000000)⟩, ⟨267, true, (10867/62500)⟩, ⟨26, true, (47733/200000)⟩, ⟨469, true, (25827/250000)⟩, ⟨28, true, (11843/100000)⟩, ⟨356, true, (12019/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [26, 45, 85, 86, 27, 14, 64], ⟨379, true, (21789/200000)⟩⟩, ⟨.polynomial 89, [57, 46, 80, 0, 86, 39, 52], ⟨479, true, (87777/500000)⟩⟩, ⟨.polynomial 37, [6, 100, 91], ⟨24, true, (84933/200000)⟩⟩, ⟨.polynomial 38, [45, 99, 15], ⟨25, true, (4197/12500)⟩⟩, ⟨.polynomial 41, [101, 98, 20], ⟨14, true, (156113/500000)⟩⟩, ⟨.polynomial 90, [102, 18, 3], ⟨49, true, (92481/250000)⟩⟩, ⟨.polynomial 91, [102, 21, 59], ⟨58, true, (100971/250000)⟩⟩, ⟨.polynomial 92, [54, 96, 44], ⟨234, false, (160433/250000)⟩⟩]
def state18 : List Endpoint := [⟨234, false, (160433/250000)⟩, ⟨58, true, (100971/250000)⟩, ⟨49, true, (92481/250000)⟩, ⟨14, true, (156113/500000)⟩, ⟨25, true, (4197/12500)⟩, ⟨24, true, (84933/200000)⟩, ⟨479, true, (87777/500000)⟩, ⟨379, true, (21789/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [97, 16, 86], ⟨245, true, (162947/500000)⟩⟩, ⟨.polynomial 44, [98, 12, 84], ⟨247, true, (5623/15625)⟩⟩, ⟨.polynomial 45, [97, 13, 81], ⟨126, true, (5623/15625)⟩⟩, ⟨.polynomial 46, [95, 18, 89], ⟨345, true, (30619/100000)⟩⟩, ⟨.polynomial 93, [75, 61, 89], ⟨358, false, (87071/200000)⟩⟩, ⟨.polynomial 94, [75, 62, 41], ⟨138, false, (157171/250000)⟩⟩, ⟨.polynomial 95, [98, 23, 19], ⟨349, true, (194603/500000)⟩⟩, ⟨.polynomial 52, [17, 73], ⟨268, true, (68597/500000)⟩⟩]
def state19 : List Endpoint := [⟨268, true, (68597/500000)⟩, ⟨349, true, (194603/500000)⟩, ⟨138, false, (157171/250000)⟩, ⟨358, false, (87071/200000)⟩, ⟨345, true, (30619/100000)⟩, ⟨126, true, (5623/15625)⟩, ⟨247, true, (5623/15625)⟩, ⟨245, true, (162947/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [111, 62], ⟨18, true, (35171/250000)⟩⟩, ⟨.polynomial 96, [112, 61], ⟨15, true, (59619/500000)⟩⟩, ⟨.polynomial 55, [9, 78], ⟨258, true, (202737/1000000)⟩⟩, ⟨.polynomial 97, [9, 59], ⟨278, true, (18941/125000)⟩⟩, ⟨.polynomial 57, [10, 85], ⟨257, true, (64481/500000)⟩⟩, ⟨.polynomial 59, [47], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 98, [4], ⟨13, true, (59619/500000)⟩⟩, ⟨.polynomial 61, [11], ⟨135, false, (69381/100000)⟩⟩]
def state20 : List Endpoint := [⟨135, false, (69381/100000)⟩, ⟨13, true, (59619/500000)⟩, ⟨123, true, (21621/200000)⟩, ⟨257, true, (64481/500000)⟩, ⟨278, true, (18941/125000)⟩, ⟨258, true, (202737/1000000)⟩, ⟨15, true, (59619/500000)⟩, ⟨18, true, (35171/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [94, 113, 122, 28, 30, 90], ⟨68, false, (534047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [95, 114, 123, 29, 75, 17], ⟨236, false, (100461/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [96, 115, 124, 30, 3, 4, 88], ⟨136, false, (30479/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [97, 116, 125, 31, 22, 117], ⟨146, true, (135621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [98, 117, 126, 32, 22, 38], ⟨469, true, (328/3125)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,8, true⟩, [99, 118, 127, 33, 12, 83, 88], ⟨168, false, (506359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [99, 9, 126, 72, 123, 61, 103], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [99, 117, 44, 73, 131, 55, 50], ⟨357, true, (208517/1000000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (208517/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨168, false, (506359/1000000)⟩, ⟨469, true, (328/3125)⟩, ⟨146, true, (135621/1000000)⟩, ⟨136, false, (30479/50000)⟩, ⟨236, false, (100461/200000)⟩, ⟨68, false, (534047/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨357, true, (208517/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨168, false, (506359/1000000)⟩, ⟨469, true, (328/3125)⟩, ⟨146, true, (135621/1000000)⟩, ⟨136, false, (30479/50000)⟩, ⟨236, false, (100461/200000)⟩, ⟨68, false, (534047/1000000)⟩, ⟨135, false, (69381/100000)⟩, ⟨257, true, (64481/500000)⟩, ⟨278, true, (18941/125000)⟩, ⟨258, true, (202737/1000000)⟩, ⟨15, true, (59619/500000)⟩, ⟨268, true, (68597/500000)⟩, ⟨349, true, (194603/500000)⟩, ⟨138, false, (157171/250000)⟩, ⟨358, false, (87071/200000)⟩, ⟨345, true, (30619/100000)⟩, ⟨126, true, (5623/15625)⟩, ⟨247, true, (5623/15625)⟩, ⟨245, true, (162947/500000)⟩, ⟨234, false, (160433/250000)⟩, ⟨58, true, (100971/250000)⟩, ⟨49, true, (92481/250000)⟩, ⟨25, true, (4197/12500)⟩, ⟨24, true, (84933/200000)⟩, ⟨379, true, (21789/200000)⟩, ⟨689, true, (155401/1000000)⟩, ⟨68, true, (270423/1000000)⟩, ⟨28, true, (11843/100000)⟩, ⟨356, true, (12019/100000)⟩, ⟨256, true, (69947/500000)⟩, ⟨249, true, (25551/62500)⟩, ⟨289, true, (165643/1000000)⟩, ⟨79, true, (10137/100000)⟩, ⟨78, true, (130671/1000000)⟩, ⟨147, true, (63113/500000)⟩, ⟨149, true, (147541/1000000)⟩, ⟨589, true, (19067/100000)⟩, ⟨359, true, (63657/250000)⟩, ⟨259, true, (199239/1000000)⟩, ⟨235, true, (54163/500000)⟩, ⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨347, true, (355821/1000000)⟩, ⟨45, true, (347223/1000000)⟩, ⟨34, true, (231863/500000)⟩, ⟨367, true, (169821/1000000)⟩, ⟨346, false, (219091/1000000)⟩, ⟨157, true, (26483/250000)⟩, ⟨347, false, (129719/200000)⟩, ⟨27, true, (61671/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨128, true, (7327/40000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 52, 56, 57, 58, 62, 65, 66, 68, 69, 71, 73, 74, 80, 81, 82, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [68, 86, 34, 51, 45, 20, 76], ⟨457, true, (43773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [69, 87, 35, 52, 23, 12, 39], ⟨578, true, (45449/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [70, 88, 36, 53, 30, 15, 29], ⟨678, true, (81311/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [68, 81, 34, 92, 72, 70], ⟨56, false, (14627/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 8, 22, 93, 95, 87, 46], ⟨368, true, (23781/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 41, 92, 24, 96, 88, 47], ⟨378, true, (5061/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [68, 42, 87, 50, 69, 61], ⟨457, false, (351287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [69, 43, 88, 51, 46, 83, 80], ⟨579, true, (29069/250000)⟩⟩]
def state22 : List Endpoint := [⟨579, true, (29069/250000)⟩, ⟨457, false, (351287/1000000)⟩, ⟨378, true, (5061/50000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (14627/25000)⟩, ⟨678, true, (81311/500000)⟩, ⟨578, true, (45449/200000)⟩, ⟨457, true, (43773/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [58, 83, 55, 92, 90, 87, 57], ⟨156, true, (34401/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [59, 84, 56, 93, 48, 85, 1], ⟨569, true, (14939/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 81, 57, 91, 72, 58], ⟨347, false, (642477/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 82, 58, 92, 96, 15], ⟨147, true, (12657/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [17, 83, 59, 93, 65, 71, 69], ⟨478, false, (591823/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 84, 60, 94, 95, 4], ⟨157, true, (107809/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 85, 61, 95, 53, 87, 4], ⟨579, true, (121703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [75, 87, 89, 93, 40, 39, 44], ⟨26, true, (244379/1000000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (244379/1000000)⟩, ⟨579, true, (121703/1000000)⟩, ⟨157, true, (107809/1000000)⟩, ⟨478, false, (591823/1000000)⟩, ⟨147, true, (12657/100000)⟩, ⟨347, false, (642477/1000000)⟩, ⟨569, true, (14939/125000)⟩, ⟨156, true, (34401/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [76, 88, 90, 94, 62, 116, 115], ⟨36, true, (288361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [77, 89, 91, 95, 60, 58, 108], ⟨236, true, (627/6250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [78, 90, 92, 96, 37, 27, 28], ⟨267, true, (94969/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [79, 91, 93, 97, 51, 59, 52], ⟨269, true, (116111/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [80, 92, 94, 98, 64, 20, 14], ⟨367, true, (94139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [81, 93, 95, 99, 74, 37], ⟨368, false, (71449/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [82, 94, 96, 100, 36, 61, 102], ⟨369, true, (3174/15625)⟩⟩, ⟨.polynomial 0, [7, 121, 112], ⟨24, true, (430379/1000000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (430379/1000000)⟩, ⟨369, true, (3174/15625)⟩, ⟨368, false, (71449/250000)⟩, ⟨367, true, (94139/500000)⟩, ⟨269, true, (116111/500000)⟩, ⟨267, true, (94969/500000)⟩, ⟨236, true, (627/6250)⟩, ⟨36, true, (288361/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨24, true, (430379/1000000)⟩, ⟨369, true, (3174/15625)⟩, ⟨368, false, (71449/250000)⟩, ⟨367, true, (94139/500000)⟩, ⟨269, true, (116111/500000)⟩, ⟨267, true, (94969/500000)⟩, ⟨236, true, (627/6250)⟩, ⟨36, true, (288361/1000000)⟩, ⟨579, true, (121703/1000000)⟩, ⟨157, true, (107809/1000000)⟩, ⟨478, false, (591823/1000000)⟩, ⟨147, true, (12657/100000)⟩, ⟨347, false, (642477/1000000)⟩, ⟨457, false, (351287/1000000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (14627/25000)⟩, ⟨678, true, (81311/500000)⟩, ⟨578, true, (45449/200000)⟩, ⟨457, true, (43773/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨168, false, (506359/1000000)⟩, ⟨469, true, (328/3125)⟩, ⟨136, false, (30479/50000)⟩, ⟨236, false, (100461/200000)⟩, ⟨68, false, (534047/1000000)⟩, ⟨135, false, (69381/100000)⟩, ⟨257, true, (64481/500000)⟩, ⟨258, true, (202737/1000000)⟩, ⟨15, true, (59619/500000)⟩, ⟨268, true, (68597/500000)⟩, ⟨138, false, (157171/250000)⟩, ⟨358, false, (87071/200000)⟩, ⟨345, true, (30619/100000)⟩, ⟨245, true, (162947/500000)⟩, ⟨234, false, (160433/250000)⟩, ⟨49, true, (92481/250000)⟩, ⟨379, true, (21789/200000)⟩, ⟨356, true, (12019/100000)⟩, ⟨78, true, (130671/1000000)⟩, ⟨149, true, (147541/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨346, false, (219091/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨128, true, (7327/40000)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 44, 45, 47, 50, 54, 59, 61, 67, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [7, 86, 72], ⟨34, true, (474361/1000000)⟩⟩, ⟨.polynomial 66, [86, 85, 19], ⟨45, true, (90273/250000)⟩⟩, ⟨.polynomial 67, [87, 84, 13], ⟨14, true, (31257/100000)⟩⟩, ⟨.polynomial 99, [87, 41, 20], ⟨58, true, (112729/250000)⟩⟩, ⟨.polynomial 68, [81, 9, 68], ⟨247, true, (187969/500000)⟩⟩, ⟨.polynomial 100, [82, 9, 26], ⟨249, true, (215091/500000)⟩⟩, ⟨.polynomial 69, [81, 80, 25], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 70, [79, 10, 71], ⟨347, true, (187139/500000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (187139/500000)⟩, ⟨129, true, (38431/125000)⟩, ⟨249, true, (215091/500000)⟩, ⟨247, true, (187969/500000)⟩, ⟨58, true, (112729/250000)⟩, ⟨14, true, (31257/100000)⟩, ⟨45, true, (90273/250000)⟩, ⟨34, true, (474361/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [77, 44, 27], ⟨139, true, (323393/1000000)⟩⟩, ⟨.polynomial 74, [73, 72, 25], ⟨478, true, (174311/500000)⟩⟩, ⟨.polynomial 3, [100, 88, 99, 50, 69], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 5, [0, 82, 90, 84, 41], ⟨234, true, (59327/500000)⟩⟩, ⟨.polynomial 5, [1, 83, 91, 85, 46], ⟨138, true, (116241/1000000)⟩⟩, ⟨.polynomial 75, [2, 50, 19, 83, 35], ⟨235, true, (109303/1000000)⟩⟩, ⟨.polynomial 76, [84, 28, 51, 1, 36], ⟨358, true, (106349/1000000)⟩⟩, ⟨.polynomial 6, [12, 92, 101, 93, 74], ⟨146, true, (33917/250000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (33917/250000)⟩, ⟨358, true, (106349/1000000)⟩, ⟨235, true, (109303/1000000)⟩, ⟨138, true, (116241/1000000)⟩, ⟨234, true, (59327/500000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨478, true, (174311/500000)⟩, ⟨139, true, (323393/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 101, [102, 10, 51, 93, 75], ⟨469, true, (337/3125)⟩⟩, ⟨.polynomial 102, [49, 56, 90, 82, 68], ⟨145, true, (33217/250000)⟩⟩, ⟨.polynomial 77, [16, 80, 46, 83, 63], ⟨59, true, (72991/500000)⟩⟩, ⟨.polynomial 10, [52, 81, 95, 84, 64], ⟨259, true, (203473/1000000)⟩⟩, ⟨.polynomial 12, [90, 86, 5, 2, 72], ⟨158, true, (350907/1000000)⟩⟩, ⟨.polynomial 13, [53, 83, 91, 86, 66], ⟨359, true, (255547/1000000)⟩⟩, ⟨.polynomial 14, [88, 84, 87, 1, 67], ⟨589, true, (95721/500000)⟩⟩, ⟨.polynomial 78, [96, 85, 14, 5, 48], ⟨149, true, (38739/250000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (38739/250000)⟩, ⟨589, true, (95721/500000)⟩, ⟨359, true, (255547/1000000)⟩, ⟨158, true, (350907/1000000)⟩, ⟨259, true, (203473/1000000)⟩, ⟨59, true, (72991/500000)⟩, ⟨145, true, (33217/250000)⟩, ⟨469, true, (337/3125)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 79, [97, 84, 93, 8, 46], ⟨147, true, (126577/1000000)⟩⟩, ⟨.polynomial 103, [110, 51, 109, 20, 38], ⟨27, true, (133667/1000000)⟩⟩, ⟨.polynomial 80, [111, 43, 110, 16, 39], ⟨78, true, (30491/200000)⟩⟩, ⟨.polynomial 81, [22, 8, 101, 25, 21, 111, 85], ⟨479, true, (93093/500000)⟩⟩, ⟨.polynomial 82, [90, 113, 4, 112, 93, 110, 73], ⟨79, true, (103623/1000000)⟩⟩, ⟨.polynomial 83, [91, 108, 20, 56, 7, 75, 54], ⟨289, true, (174431/1000000)⟩⟩, ⟨.polynomial 26, [91, 108, 59, 12, 57, 14, 79], ⟨256, true, (2929/20000)⟩⟩, ⟨.polynomial 27, [92, 104, 45, 13, 16, 15, 80], ⟨356, true, (6083/50000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (6083/50000)⟩, ⟨256, true, (2929/20000)⟩, ⟨289, true, (174431/1000000)⟩, ⟨79, true, (103623/1000000)⟩, ⟨479, true, (93093/500000)⟩, ⟨78, true, (30491/200000)⟩, ⟨27, true, (133667/1000000)⟩, ⟨147, true, (126577/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [32, 93, 109, 28, 118, 59, 82], ⟨26, true, (10431/40000)⟩⟩, ⟨.polynomial 31, [110, 50, 97, 60, 28, 94, 83], ⟨267, true, (12117/62500)⟩⟩, ⟨.polynomial 32, [33, 95, 32, 48, 122, 97, 86], ⟨68, true, (137703/500000)⟩⟩, ⟨.polynomial 33, [17, 49, 105, 98, 108, 96, 87], ⟨168, true, (272701/1000000)⟩⟩, ⟨.polynomial 88, [98, 99, 12, 97, 101, 0, 81], ⟨689, true, (79119/500000)⟩⟩, ⟨.polynomial 36, [25, 56, 110, 111, 26, 9, 90], ⟨379, true, (56521/500000)⟩⟩, ⟨.polynomial 89, [70, 57, 20, 0, 111, 46, 63], ⟨479, true, (196981/1000000)⟩⟩, ⟨.polynomial 37, [6, 125, 116], ⟨24, true, (17871/40000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (17871/40000)⟩, ⟨479, true, (196981/1000000)⟩, ⟨379, true, (56521/500000)⟩, ⟨689, true, (79119/500000)⟩, ⟨168, true, (272701/1000000)⟩, ⟨68, true, (137703/500000)⟩, ⟨267, true, (12117/62500)⟩, ⟨26, true, (10431/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨24, true, (17871/40000)⟩, ⟨479, true, (196981/1000000)⟩, ⟨379, true, (56521/500000)⟩, ⟨689, true, (79119/500000)⟩, ⟨168, true, (272701/1000000)⟩, ⟨68, true, (137703/500000)⟩, ⟨267, true, (12117/62500)⟩, ⟨26, true, (10431/40000)⟩, ⟨356, true, (6083/50000)⟩, ⟨256, true, (2929/20000)⟩, ⟨289, true, (174431/1000000)⟩, ⟨79, true, (103623/1000000)⟩, ⟨78, true, (30491/200000)⟩, ⟨27, true, (133667/1000000)⟩, ⟨147, true, (126577/1000000)⟩, ⟨149, true, (38739/250000)⟩, ⟨589, true, (95721/500000)⟩, ⟨359, true, (255547/1000000)⟩, ⟨259, true, (203473/1000000)⟩, ⟨145, true, (33217/250000)⟩, ⟨469, true, (337/3125)⟩, ⟨235, true, (109303/1000000)⟩, ⟨138, true, (116241/1000000)⟩, ⟨234, true, (59327/500000)⟩, ⟨347, true, (187139/500000)⟩, ⟨129, true, (38431/125000)⟩, ⟨45, true, (90273/250000)⟩, ⟨34, true, (474361/1000000)⟩, ⟨369, true, (3174/15625)⟩, ⟨368, false, (71449/250000)⟩, ⟨367, true, (94139/500000)⟩, ⟨269, true, (116111/500000)⟩, ⟨579, true, (121703/1000000)⟩, ⟨157, true, (107809/1000000)⟩, ⟨478, false, (591823/1000000)⟩, ⟨347, false, (642477/1000000)⟩, ⟨56, false, (14627/25000)⟩, ⟨578, true, (45449/200000)⟩, ⟨168, false, (506359/1000000)⟩, ⟨136, false, (30479/50000)⟩, ⟨236, false, (100461/200000)⟩, ⟨68, false, (534047/1000000)⟩, ⟨358, false, (87071/200000)⟩, ⟨346, false, (219091/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 26, 27, 28, 32, 33, 38, 39, 41, 42, 43, 44, 48, 49, 50, 52, 55, 57, 60, 62, 63, 64, 71, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [85, 82, 14], ⟨14, true, (312577/1000000)⟩⟩, ⟨.polynomial 90, [86, 12, 2], ⟨49, true, (98401/250000)⟩⟩, ⟨.polynomial 91, [86, 14, 39], ⟨58, true, (4727/10000)⟩⟩, ⟨.polynomial 92, [43, 80, 46], ⟨234, false, (157099/250000)⟩⟩, ⟨.polynomial 43, [81, 13, 71], ⟨245, true, (6649/20000)⟩⟩, ⟨.polynomial 44, [82, 11, 70], ⟨247, true, (11871/31250)⟩⟩, ⟨.polynomial 104, [83, 37, 26], ⟨249, true, (216531/500000)⟩⟩, ⟨.polynomial 45, [82, 13, 68], ⟨126, true, (11871/31250)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (11871/31250)⟩, ⟨249, true, (216531/500000)⟩, ⟨247, true, (11871/31250)⟩, ⟨245, true, (6649/20000)⟩, ⟨234, false, (157099/250000)⟩, ⟨58, true, (4727/10000)⟩, ⟨49, true, (98401/250000)⟩, ⟨14, true, (312577/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [80, 16, 75], ⟨345, true, (15383/50000)⟩⟩, ⟨.polynomial 95, [81, 37, 29], ⟨349, true, (50497/125000)⟩⟩, ⟨.polynomial 105, [49, 39, 14], ⟨138, false, (24907/40000)⟩⟩, ⟨.polynomial 106, [18, 52], ⟨28, true, (124639/1000000)⟩⟩, ⟨.polynomial 52, [17, 61], ⟨268, true, (69861/500000)⟩⟩, ⟨.polynomial 96, [96, 49], ⟨15, true, (14929/125000)⟩⟩, ⟨.polynomial 55, [9, 65], ⟨258, true, (41363/200000)⟩⟩, ⟨.polynomial 97, [9, 49], ⟨278, true, (160109/1000000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (160109/1000000)⟩, ⟨258, true, (41363/200000)⟩, ⟨15, true, (14929/125000)⟩, ⟨268, true, (69861/500000)⟩, ⟨28, true, (124639/1000000)⟩, ⟨138, false, (24907/40000)⟩, ⟨349, true, (50497/125000)⟩, ⟨345, true, (15383/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 107, [8, 54], ⟨128, true, (38369/200000)⟩⟩, ⟨.polynomial 57, [11, 72], ⟨257, true, (136129/1000000)⟩⟩, ⟨.polynomial 59, [41], ⟨123, true, (59327/500000)⟩⟩, ⟨.polynomial 98, [5], ⟨13, true, (14929/125000)⟩⟩, ⟨.polynomial 60, [39], ⟨134, false, (216783/250000)⟩⟩, ⟨.polynomial 61, [12], ⟨135, false, (34617/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [82, 99, 108, 29, 81, 79], ⟨56, false, (292151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [83, 100, 109, 30, 11, 79], ⟨68, false, (53321/100000)⟩⟩]
def state32 : List Endpoint := [⟨68, false, (53321/100000)⟩, ⟨56, false, (292151/500000)⟩, ⟨135, false, (34617/50000)⟩, ⟨134, false, (216783/250000)⟩, ⟨13, true, (14929/125000)⟩, ⟨123, true, (59327/500000)⟩, ⟨257, true, (136129/1000000)⟩, ⟨128, true, (38369/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [84, 101, 110, 31, 70, 20], ⟨236, false, (123141/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [85, 102, 111, 32, 5, 6, 4], ⟨136, false, (300647/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [86, 103, 112, 33, 52, 21], ⟨456, true, (93477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [87, 104, 113, 34, 26, 105], ⟨146, true, (135669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [88, 105, 114, 35, 26, 21], ⟨469, true, (5571/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [88, 11, 113, 42, 110, 54, 92], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [88, 104, 41, 43, 118, 51, 47], ⟨357, true, (211947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [89, 105, 42, 44, 57, 26, 97], ⟨457, true, (7177/40000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (7177/40000)⟩, ⟨357, true, (211947/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨469, true, (5571/50000)⟩, ⟨146, true, (135669/1000000)⟩, ⟨456, true, (93477/1000000)⟩, ⟨136, false, (300647/500000)⟩, ⟨236, false, (123141/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [90, 106, 43, 45, 29, 17, 48], ⟨578, true, (119827/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [91, 107, 44, 46, 38, 20, 36], ⟨678, true, (33189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 6, 26, 111, 113, 105, 56], ⟨368, true, (19093/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [89, 49, 110, 29, 114, 106, 57], ⟨378, true, (3221/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 50, 105, 60, 89, 83], ⟨457, false, (43333/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [72, 102, 67, 109, 107, 56, 70], ⟨156, true, (88469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [73, 103, 68, 110, 55, 104, 70], ⟨569, true, (120683/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 100, 69, 108, 18, 82], ⟨347, false, (316393/500000)⟩⟩]
def state34 : List Endpoint := [⟨347, false, (316393/500000)⟩, ⟨569, true, (120683/1000000)⟩, ⟨156, true, (88469/500000)⟩, ⟨457, false, (43333/125000)⟩, ⟨378, true, (3221/31250)⟩, ⟨368, true, (19093/200000)⟩, ⟨678, true, (33189/200000)⟩, ⟨578, true, (119827/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, false, (316393/500000)⟩, ⟨569, true, (120683/1000000)⟩, ⟨156, true, (88469/500000)⟩, ⟨457, false, (43333/125000)⟩, ⟨378, true, (3221/31250)⟩, ⟨368, true, (19093/200000)⟩, ⟨678, true, (33189/200000)⟩, ⟨578, true, (119827/500000)⟩, ⟨457, true, (7177/40000)⟩, ⟨357, true, (211947/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨469, true, (5571/50000)⟩, ⟨146, true, (135669/1000000)⟩, ⟨456, true, (93477/1000000)⟩, ⟨136, false, (300647/500000)⟩, ⟨236, false, (123141/250000)⟩, ⟨68, false, (53321/100000)⟩, ⟨56, false, (292151/500000)⟩, ⟨135, false, (34617/50000)⟩, ⟨123, true, (59327/500000)⟩, ⟨257, true, (136129/1000000)⟩, ⟨128, true, (38369/200000)⟩, ⟨278, true, (160109/1000000)⟩, ⟨258, true, (41363/200000)⟩, ⟨15, true, (14929/125000)⟩, ⟨268, true, (69861/500000)⟩, ⟨138, false, (24907/40000)⟩, ⟨349, true, (50497/125000)⟩, ⟨249, true, (216531/500000)⟩, ⟨247, true, (11871/31250)⟩, ⟨234, false, (157099/250000)⟩, ⟨49, true, (98401/250000)⟩, ⟨24, true, (17871/40000)⟩, ⟨479, true, (196981/1000000)⟩, ⟨379, true, (56521/500000)⟩, ⟨168, true, (272701/1000000)⟩, ⟨356, true, (6083/50000)⟩, ⟨256, true, (2929/20000)⟩, ⟨289, true, (174431/1000000)⟩, ⟨78, true, (30491/200000)⟩, ⟨149, true, (38739/250000)⟩, ⟨359, true, (255547/1000000)⟩, ⟨259, true, (203473/1000000)⟩, ⟨234, true, (59327/500000)⟩, ⟨347, true, (187139/500000)⟩, ⟨34, true, (474361/1000000)⟩, ⟨367, true, (94139/500000)⟩, ⟨358, false, (87071/200000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨468, false, (200597/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 34, 36, 38, 40, 41, 42, 44, 48, 49, 50, 52, 55, 57, 58, 63, 64, 67, 70, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 65, 46, 72, 76, 12], ⟨147, true, (128321/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [15, 66, 47, 73, 50, 55, 53], ⟨478, false, (294801/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 67, 48, 74, 75, 4], ⟨157, true, (55029/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 68, 49, 75, 44, 70, 4], ⟨579, true, (61211/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [59, 70, 72, 17, 49, 95, 94], ⟨36, true, (7273/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [60, 71, 73, 18, 34, 25, 27], ⟨267, true, (100281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [61, 72, 74, 19, 34, 48, 44], ⟨269, true, (243633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [62, 73, 75, 20, 64, 81], ⟨346, false, (109201/500000)⟩⟩]
def state35 : List Endpoint := [⟨346, false, (109201/500000)⟩, ⟨269, true, (243633/1000000)⟩, ⟨267, true, (100281/500000)⟩, ⟨36, true, (7273/25000)⟩, ⟨579, true, (61211/500000)⟩, ⟨157, true, (55029/500000)⟩, ⟨478, false, (294801/500000)⟩, ⟨147, true, (128321/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [63, 74, 76, 21, 52, 17, 12], ⟨367, true, (24313/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [64, 75, 77, 22, 58, 56], ⟨368, false, (285259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [65, 76, 78, 23, 37, 51, 81], ⟨369, true, (206911/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [65, 46, 79, 23, 54, 30, 93], ⟨236, true, (105459/1000000)⟩⟩, ⟨.polynomial 65, [7, 101, 87], ⟨34, true, (11923/25000)⟩⟩, ⟨.polynomial 66, [101, 100, 21], ⟨45, true, (14617/40000)⟩⟩, ⟨.polynomial 67, [102, 99, 13], ⟨14, true, (314321/1000000)⟩⟩, ⟨.polynomial 99, [102, 54, 22], ⟨58, true, (485109/1000000)⟩⟩]
def state36 : List Endpoint := [⟨58, true, (485109/1000000)⟩, ⟨14, true, (314321/1000000)⟩, ⟨45, true, (14617/40000)⟩, ⟨34, true, (11923/25000)⟩, ⟨236, true, (105459/1000000)⟩, ⟨369, true, (206911/1000000)⟩, ⟨368, false, (285259/1000000)⟩, ⟨367, true, (24313/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 108, [96, 53, 29], ⟨245, true, (332927/1000000)⟩⟩, ⟨.polynomial 68, [97, 11, 86], ⟨247, true, (193281/500000)⟩⟩, ⟨.polynomial 100, [98, 11, 29], ⟨249, true, (448053/1000000)⟩⟩, ⟨.polynomial 109, [97, 13, 84], ⟨126, true, (193281/500000)⟩⟩, ⟨.polynomial 69, [98, 97, 30], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 110, [96, 57, 34], ⟨345, true, (308137/1000000)⟩⟩, ⟨.polynomial 70, [97, 13, 91], ⟨347, true, (47563/125000)⟩⟩, ⟨.polynomial 72, [95, 57, 33], ⟨139, true, (65589/200000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (65589/200000)⟩, ⟨347, true, (47563/125000)⟩, ⟨345, true, (308137/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨126, true, (193281/500000)⟩, ⟨249, true, (448053/1000000)⟩, ⟨247, true, (193281/500000)⟩, ⟨245, true, (332927/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [37, 92, 90], ⟨458, true, (279477/1000000)⟩⟩, ⟨.polynomial 74, [94, 93, 31], ⟨478, true, (70389/200000)⟩⟩, ⟨.polynomial 5, [45, 100, 108, 102, 52], ⟨234, true, (60687/500000)⟩⟩, ⟨.polynomial 5, [46, 101, 109, 103, 57], ⟨138, true, (120269/1000000)⟩⟩, ⟨.polynomial 75, [47, 64, 16, 101, 42], ⟨235, true, (7361/62500)⟩⟩, ⟨.polynomial 76, [102, 34, 65, 1, 43], ⟨358, true, (109217/1000000)⟩⟩, ⟨.polynomial 111, [0, 6, 71, 2, 48], ⟨389, true, (769/8000)⟩⟩, ⟨.polynomial 112, [17, 111, 120, 14, 95], ⟨456, true, (753/8000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (753/8000)⟩, ⟨389, true, (769/8000)⟩, ⟨358, true, (109217/1000000)⟩, ⟨235, true, (7361/62500)⟩, ⟨138, true, (120269/1000000)⟩, ⟨234, true, (60687/500000)⟩, ⟨478, true, (70389/200000)⟩, ⟨458, true, (279477/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 6, [17, 112, 121, 113, 96], ⟨146, true, (4247/31250)⟩⟩, ⟨.polynomial 101, [122, 14, 64, 113, 97], ⟨469, true, (709/6250)⟩⟩, ⟨.polynomial 102, [12, 74, 110, 104, 90], ⟨145, true, (135983/1000000)⟩⟩, ⟨.polynomial 77, [21, 102, 59, 105, 86], ⟨59, true, (73679/500000)⟩⟩, ⟨.polynomial 10, [19, 103, 115, 106, 87], ⟨259, true, (20561/100000)⟩⟩, ⟨.polynomial 12, [110, 12, 7, 2, 94], ⟨158, true, (70601/200000)⟩⟩, ⟨.polynomial 13, [16, 105, 111, 108, 89], ⟨359, true, (256139/1000000)⟩⟩, ⟨.polynomial 14, [14, 106, 109, 1, 90], ⟨589, true, (6007/31250)⟩⟩]
def state39 : List Endpoint := [⟨589, true, (6007/31250)⟩, ⟨359, true, (256139/1000000)⟩, ⟨158, true, (70601/200000)⟩, ⟨259, true, (20561/100000)⟩, ⟨59, true, (73679/500000)⟩, ⟨145, true, (135983/1000000)⟩, ⟨469, true, (709/6250)⟩, ⟨146, true, (4247/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨589, true, (6007/31250)⟩, ⟨359, true, (256139/1000000)⟩, ⟨259, true, (20561/100000)⟩, ⟨59, true, (73679/500000)⟩, ⟨145, true, (135983/1000000)⟩, ⟨469, true, (709/6250)⟩, ⟨146, true, (4247/31250)⟩, ⟨456, true, (753/8000)⟩, ⟨389, true, (769/8000)⟩, ⟨358, true, (109217/1000000)⟩, ⟨235, true, (7361/62500)⟩, ⟨138, true, (120269/1000000)⟩, ⟨234, true, (60687/500000)⟩, ⟨478, true, (70389/200000)⟩, ⟨458, true, (279477/1000000)⟩, ⟨139, true, (65589/200000)⟩, ⟨347, true, (47563/125000)⟩, ⟨345, true, (308137/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨126, true, (193281/500000)⟩, ⟨247, true, (193281/500000)⟩, ⟨58, true, (485109/1000000)⟩, ⟨45, true, (14617/40000)⟩, ⟨34, true, (11923/25000)⟩, ⟨369, true, (206911/1000000)⟩, ⟨368, false, (285259/1000000)⟩, ⟨367, true, (24313/125000)⟩, ⟨346, false, (109201/500000)⟩, ⟨269, true, (243633/1000000)⟩, ⟨579, true, (61211/500000)⟩, ⟨157, true, (55029/500000)⟩, ⟨478, false, (294801/500000)⟩, ⟨347, false, (316393/500000)⟩, ⟨457, false, (43333/125000)⟩, ⟨368, true, (19093/200000)⟩, ⟨578, true, (119827/500000)⟩, ⟨357, true, (211947/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨136, false, (300647/500000)⟩, ⟨236, false, (123141/250000)⟩, ⟨68, false, (53321/100000)⟩, ⟨56, false, (292151/500000)⟩, ⟨135, false, (34617/50000)⟩, ⟨123, true, (59327/500000)⟩, ⟨257, true, (136129/1000000)⟩, ⟨128, true, (38369/200000)⟩, ⟨278, true, (160109/1000000)⟩, ⟨258, true, (41363/200000)⟩, ⟨268, true, (69861/500000)⟩, ⟨24, true, (17871/40000)⟩, ⟨479, true, (196981/1000000)⟩, ⟨289, true, (174431/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 40, 43, 45, 47, 49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 72, 73, 78, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 78, [78, 70, 15, 4, 42], ⟨149, true, (78817/500000)⟩⟩, ⟨.polynomial 79, [79, 69, 75, 7, 39], ⟨147, true, (64179/500000)⟩⟩, ⟨.polynomial 103, [92, 46, 91, 22, 35], ⟨27, true, (70111/500000)⟩⟩, ⟨.polynomial 113, [93, 39, 92, 19, 36], ⟨37, true, (158937/1000000)⟩⟩, ⟨.polynomial 80, [94, 39, 93, 17, 37], ⟨78, true, (158709/1000000)⟩⟩, ⟨.polynomial 114, [74, 54, 53, 27, 52, 96, 68], ⟨256, true, (14853/100000)⟩⟩, ⟨.polynomial 115, [52, 9, 57, 95, 85, 27, 72], ⟨789, true, (123087/1000000)⟩⟩, ⟨.polynomial 82, [77, 97, 6, 96, 80, 94, 62], ⟨79, true, (104437/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (104437/1000000)⟩, ⟨789, true, (123087/1000000)⟩, ⟨256, true, (14853/100000)⟩, ⟨78, true, (158709/1000000)⟩, ⟨37, true, (158937/1000000)⟩, ⟨27, true, (70111/500000)⟩, ⟨147, true, (64179/500000)⟩, ⟨149, true, (78817/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 83, [78, 92, 23, 55, 9, 53, 50], ⟨289, true, (18143/100000)⟩⟩, ⟨.polynomial 27, [78, 87, 43, 13, 18, 15, 66], ⟨356, true, (61333/500000)⟩⟩, ⟨.polynomial 28, [59, 79, 92, 31, 101, 57, 68], ⟨26, true, (136963/500000)⟩⟩, ⟨.polynomial 32, [34, 80, 33, 45, 104, 82, 71], ⟨68, true, (277071/1000000)⟩⟩, ⟨.polynomial 33, [16, 46, 87, 83, 90, 81, 72], ⟨168, true, (273437/1000000)⟩⟩, ⟨.polynomial 88, [83, 84, 12, 82, 86, 0, 68], ⟨689, true, (39819/250000)⟩⟩, ⟨.polynomial 36, [26, 51, 92, 93, 57, 64, 75], ⟨379, true, (117183/1000000)⟩⟩, ⟨.polynomial 89, [32, 52, 19, 0, 93, 44, 57], ⟨479, true, (99993/500000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (99993/500000)⟩, ⟨379, true, (117183/1000000)⟩, ⟨689, true, (39819/250000)⟩, ⟨168, true, (273437/1000000)⟩, ⟨68, true, (277071/1000000)⟩, ⟨26, true, (136963/500000)⟩, ⟨356, true, (61333/500000)⟩, ⟨289, true, (18143/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [5, 107, 98], ⟨24, true, (229963/500000)⟩⟩, ⟨.polynomial 116, [13, 9, 2], ⟨39, true, (380557/1000000)⟩⟩, ⟨.polynomial 41, [108, 105, 16], ⟨14, true, (157179/500000)⟩⟩, ⟨.polynomial 90, [109, 11, 3], ⟨49, true, (397423/1000000)⟩⟩, ⟨.polynomial 91, [109, 15, 55], ⟨58, true, (491363/1000000)⟩⟩, ⟨.polynomial 92, [60, 103, 48], ⟨234, false, (308983/500000)⟩⟩, ⟨.polynomial 43, [104, 16, 29], ⟨245, true, (67131/200000)⟩⟩, ⟨.polynomial 104, [105, 51, 28], ⟨249, true, (450073/1000000)⟩⟩]
def state42 : List Endpoint := [⟨249, true, (450073/1000000)⟩, ⟨245, true, (67131/200000)⟩, ⟨234, false, (308983/500000)⟩, ⟨58, true, (491363/1000000)⟩, ⟨49, true, (397423/1000000)⟩, ⟨14, true, (157179/500000)⟩, ⟨39, true, (380557/1000000)⟩, ⟨24, true, (229963/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [101, 14, 31], ⟨345, true, (309791/1000000)⟩⟩, ⟨.polynomial 93, [85, 78, 39], ⟨358, false, (217439/500000)⟩⟩, ⟨.polynomial 95, [103, 50, 31], ⟨349, true, (413351/1000000)⟩⟩, ⟨.polynomial 105, [65, 52, 14], ⟨138, false, (153279/250000)⟩⟩, ⟨.polynomial 117, [35, 86, 97], ⟨468, false, (12467/62500)⟩⟩, ⟨.polynomial 106, [18, 69], ⟨28, true, (131149/1000000)⟩⟩, ⟨.polynomial 52, [18, 86], ⟨268, true, (70283/500000)⟩⟩, ⟨.polynomial 96, [119, 72], ⟨15, true, (29911/250000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (29911/250000)⟩, ⟨268, true, (70283/500000)⟩, ⟨28, true, (131149/1000000)⟩, ⟨468, false, (12467/62500)⟩, ⟨138, false, (153279/250000)⟩, ⟨349, true, (413351/1000000)⟩, ⟨358, false, (217439/500000)⟩, ⟨345, true, (309791/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨15, true, (29911/250000)⟩, ⟨268, true, (70283/500000)⟩, ⟨28, true, (131149/1000000)⟩, ⟨468, false, (12467/62500)⟩, ⟨138, false, (153279/250000)⟩, ⟨349, true, (413351/1000000)⟩, ⟨358, false, (217439/500000)⟩, ⟨345, true, (309791/1000000)⟩, ⟨249, true, (450073/1000000)⟩, ⟨245, true, (67131/200000)⟩, ⟨234, false, (308983/500000)⟩, ⟨58, true, (491363/1000000)⟩, ⟨49, true, (397423/1000000)⟩, ⟨14, true, (157179/500000)⟩, ⟨39, true, (380557/1000000)⟩, ⟨24, true, (229963/500000)⟩, ⟨479, true, (99993/500000)⟩, ⟨379, true, (117183/1000000)⟩, ⟨689, true, (39819/250000)⟩, ⟨168, true, (273437/1000000)⟩, ⟨68, true, (277071/1000000)⟩, ⟨26, true, (136963/500000)⟩, ⟨356, true, (61333/500000)⟩, ⟨289, true, (18143/100000)⟩, ⟨79, true, (104437/1000000)⟩, ⟨789, true, (123087/1000000)⟩, ⟨256, true, (14853/100000)⟩, ⟨78, true, (158709/1000000)⟩, ⟨27, true, (70111/500000)⟩, ⟨147, true, (64179/500000)⟩, ⟨149, true, (78817/500000)⟩, ⟨589, true, (6007/31250)⟩, ⟨359, true, (256139/1000000)⟩, ⟨259, true, (20561/100000)⟩, ⟨145, true, (135983/1000000)⟩, ⟨389, true, (769/8000)⟩, ⟨235, true, (7361/62500)⟩, ⟨138, true, (120269/1000000)⟩, ⟨234, true, (60687/500000)⟩, ⟨347, true, (47563/125000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨126, true, (193281/500000)⟩, ⟨247, true, (193281/500000)⟩, ⟨45, true, (14617/40000)⟩, ⟨34, true, (11923/25000)⟩, ⟨367, true, (24313/125000)⟩, ⟨346, false, (109201/500000)⟩, ⟨579, true, (61211/500000)⟩, ⟨157, true, (55029/500000)⟩, ⟨478, false, (294801/500000)⟩, ⟨347, false, (316393/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 40, 42, 43, 44, 48, 50, 51, 52, 54, 55, 58, 59, 61, 62, 63, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [9, 57], ⟨258, true, (208809/1000000)⟩⟩, ⟨.polynomial 97, [43, 50], ⟨278, true, (20471/125000)⟩⟩, ⟨.polynomial 57, [44, 63], ⟨257, true, (69263/500000)⟩⟩, ⟨.polynomial 59, [41], ⟨123, true, (60687/500000)⟩⟩, ⟨.polynomial 98, [4], ⟨13, true, (29911/250000)⟩⟩, ⟨.polynomial 60, [39], ⟨134, false, (864017/1000000)⟩⟩, ⟨.polynomial 61, [13], ⟨135, false, (690209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 88, 97, 28, 72, 70], ⟨56, false, (291831/500000)⟩⟩]
def state44 : List Endpoint := [⟨56, false, (291831/500000)⟩, ⟨135, false, (690209/1000000)⟩, ⟨134, false, (864017/1000000)⟩, ⟨13, true, (29911/250000)⟩, ⟨123, true, (60687/500000)⟩, ⟨257, true, (69263/500000)⟩, ⟨278, true, (20471/125000)⟩, ⟨258, true, (208809/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [74, 89, 98, 29, 10, 70], ⟨68, false, (532333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [75, 90, 99, 30, 62, 19], ⟨236, false, (96989/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [76, 91, 100, 31, 5, 6, 4], ⟨136, false, (18707/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [77, 92, 101, 32, 54, 20], ⟨456, true, (94493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [78, 93, 102, 33, 25, 94], ⟨146, true, (135909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [79, 94, 103, 34, 25, 21], ⟨469, true, (114227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [79, 11, 102, 42, 99, 54, 83], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [79, 93, 39, 43, 107, 51, 47], ⟨357, true, (218797/1000000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (218797/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨469, true, (114227/1000000)⟩, ⟨146, true, (135909/1000000)⟩, ⟨456, true, (94493/1000000)⟩, ⟨136, false, (18707/31250)⟩, ⟨236, false, (96989/200000)⟩, ⟨68, false, (532333/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 94, 40, 44, 59, 25, 88], ⟨457, true, (90523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [81, 95, 41, 45, 28, 16, 48], ⟨578, true, (121783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [82, 96, 42, 46, 38, 19, 36], ⟨678, true, (167179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 6, 60, 100, 102, 94, 56], ⟨368, true, (95893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 49, 99, 62, 103, 95, 57], ⟨378, true, (52513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 50, 94, 60, 80, 75], ⟨457, false, (5392/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [72, 93, 67, 98, 96, 56, 70], ⟨156, true, (180427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [73, 94, 68, 99, 55, 95, 70], ⟨569, true, (1213/10000)⟩⟩]
def state46 : List Endpoint := [⟨569, true, (1213/10000)⟩, ⟨156, true, (180427/1000000)⟩, ⟨457, false, (5392/15625)⟩, ⟨378, true, (52513/500000)⟩, ⟨368, true, (95893/1000000)⟩, ⟨678, true, (167179/1000000)⟩, ⟨578, true, (121783/500000)⟩, ⟨457, true, (90523/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 91, 69, 97, 18, 70], ⟨347, false, (629487/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 92, 70, 98, 102, 12], ⟨147, true, (128931/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [15, 93, 71, 99, 78, 82, 29], ⟨478, false, (588699/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 94, 72, 100, 101, 4], ⟨157, true, (11109/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 95, 73, 101, 60, 97, 4], ⟨579, true, (122741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [86, 97, 99, 17, 73, 121, 120], ⟨36, true, (58307/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [87, 98, 100, 18, 72, 27, 28], ⟨267, true, (204363/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [88, 99, 101, 19, 39, 64, 54], ⟨269, true, (251871/1000000)⟩⟩]
def state47 : List Endpoint := [⟨269, true, (251871/1000000)⟩, ⟨267, true, (204363/1000000)⟩, ⟨36, true, (58307/200000)⟩, ⟨579, true, (122741/1000000)⟩, ⟨157, true, (11109/100000)⟩, ⟨478, false, (588699/1000000)⟩, ⟨147, true, (128931/1000000)⟩, ⟨347, false, (629487/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [89, 100, 102, 20, 91, 107], ⟨346, false, (43387/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [90, 101, 103, 21, 72, 17, 12], ⟨367, true, (24833/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [91, 102, 104, 22, 86, 40], ⟨368, false, (283869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [92, 103, 105, 23, 40, 67, 70], ⟨369, true, (21093/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [93, 104, 106, 24, 52, 7, 61], ⟨679, true, (141407/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [93, 56, 107, 24, 75, 33, 120], ⟨236, true, (13351/125000)⟩⟩, ⟨.polynomial 65, [8, 128, 114], ⟨34, true, (95507/200000)⟩⟩, ⟨.polynomial 66, [128, 127, 22], ⟨45, true, (183523/500000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (183523/500000)⟩, ⟨34, true, (95507/200000)⟩, ⟨236, true, (13351/125000)⟩, ⟨679, true, (141407/1000000)⟩, ⟨369, true, (21093/100000)⟩, ⟨368, false, (283869/1000000)⟩, ⟨367, true, (24833/125000)⟩, ⟨346, false, (43387/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨45, true, (183523/500000)⟩, ⟨34, true, (95507/200000)⟩, ⟨236, true, (13351/125000)⟩, ⟨679, true, (141407/1000000)⟩, ⟨369, true, (21093/100000)⟩, ⟨368, false, (283869/1000000)⟩, ⟨367, true, (24833/125000)⟩, ⟨346, false, (43387/200000)⟩, ⟨269, true, (251871/1000000)⟩, ⟨267, true, (204363/1000000)⟩, ⟨579, true, (122741/1000000)⟩, ⟨157, true, (11109/100000)⟩, ⟨478, false, (588699/1000000)⟩, ⟨147, true, (128931/1000000)⟩, ⟨347, false, (629487/1000000)⟩, ⟨156, true, (180427/1000000)⟩, ⟨457, false, (5392/15625)⟩, ⟨368, true, (95893/1000000)⟩, ⟨678, true, (167179/1000000)⟩, ⟨578, true, (121783/500000)⟩, ⟨357, true, (218797/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨469, true, (114227/1000000)⟩, ⟨456, true, (94493/1000000)⟩, ⟨136, false, (18707/31250)⟩, ⟨236, false, (96989/200000)⟩, ⟨68, false, (532333/1000000)⟩, ⟨56, false, (291831/500000)⟩, ⟨135, false, (690209/1000000)⟩, ⟨123, true, (60687/500000)⟩, ⟨257, true, (69263/500000)⟩, ⟨278, true, (20471/125000)⟩, ⟨258, true, (208809/1000000)⟩, ⟨15, true, (29911/250000)⟩, ⟨268, true, (70283/500000)⟩, ⟨28, true, (131149/1000000)⟩, ⟨138, false, (153279/250000)⟩, ⟨234, false, (308983/500000)⟩, ⟨49, true, (397423/1000000)⟩, ⟨39, true, (380557/1000000)⟩, ⟨24, true, (229963/500000)⟩, ⟨479, true, (99993/500000)⟩, ⟨379, true, (117183/1000000)⟩, ⟨356, true, (61333/500000)⟩, ⟨289, true, (18143/100000)⟩, ⟨79, true, (104437/1000000)⟩, ⟨256, true, (14853/100000)⟩, ⟨78, true, (158709/1000000)⟩, ⟨149, true, (78817/500000)⟩, ⟨359, true, (256139/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 44, 50, 52, 54, 55, 56, 57, 62, 63, 64, 66, 67, 70, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [88, 85, 13], ⟨14, true, (314931/1000000)⟩⟩, ⟨.polynomial 99, [88, 48, 20], ⟨58, true, (19811/40000)⟩⟩, ⟨.polynomial 118, [85, 47, 5], ⟨69, true, (84711/250000)⟩⟩, ⟨.polynomial 108, [83, 49, 26], ⟨245, true, (336023/1000000)⟩⟩, ⟨.polynomial 68, [84, 13, 74], ⟨247, true, (390363/1000000)⟩⟩, ⟨.polynomial 100, [85, 13, 27], ⟨249, true, (229549/500000)⟩⟩, ⟨.polynomial 109, [84, 15, 72], ⟨126, true, (390363/1000000)⟩⟩, ⟨.polynomial 69, [85, 84, 28], ⟨129, true, (61593/200000)⟩⟩]
def state49 : List Endpoint := [⟨129, true, (61593/200000)⟩, ⟨126, true, (390363/1000000)⟩, ⟨249, true, (229549/500000)⟩, ⟨247, true, (390363/1000000)⟩, ⟨245, true, (336023/1000000)⟩, ⟨69, true, (84711/250000)⟩, ⟨58, true, (19811/40000)⟩, ⟨14, true, (314931/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 110, [83, 51, 31], ⟨345, true, (310159/1000000)⟩⟩, ⟨.polynomial 70, [84, 15, 79], ⟨347, true, (48083/125000)⟩⟩, ⟨.polynomial 72, [82, 52, 31], ⟨139, true, (83037/250000)⟩⟩, ⟨.polynomial 2, [34, 80, 78], ⟨458, true, (280493/1000000)⟩⟩, ⟨.polynomial 74, [82, 81, 30], ⟨478, true, (353179/1000000)⟩⟩, ⟨.polynomial 5, [42, 87, 95, 89, 49], ⟨234, true, (123679/1000000)⟩⟩, ⟨.polynomial 5, [43, 88, 96, 90, 51], ⟨138, true, (30677/250000)⟩⟩, ⟨.polynomial 75, [44, 58, 17, 88, 39], ⟨235, true, (120263/1000000)⟩⟩]
def state50 : List Endpoint := [⟨235, true, (120263/1000000)⟩, ⟨138, true, (30677/250000)⟩, ⟨234, true, (123679/1000000)⟩, ⟨478, true, (353179/1000000)⟩, ⟨458, true, (280493/1000000)⟩, ⟨139, true, (83037/250000)⟩, ⟨347, true, (48083/125000)⟩, ⟨345, true, (310159/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [89, 33, 59, 1, 40], ⟨358, true, (27697/250000)⟩⟩, ⟨.polynomial 111, [0, 6, 66, 2, 45], ⟨389, true, (98851/1000000)⟩⟩, ⟨.polynomial 112, [18, 98, 107, 14, 83], ⟨456, true, (94761/1000000)⟩⟩, ⟨.polynomial 6, [18, 99, 108, 100, 84], ⟨146, true, (67993/500000)⟩⟩, ⟨.polynomial 101, [109, 14, 58, 100, 85], ⟨469, true, (28861/250000)⟩⟩, ⟨.polynomial 102, [12, 69, 97, 92, 78], ⟨145, true, (137369/1000000)⟩⟩, ⟨.polynomial 77, [22, 90, 55, 93, 75], ⟨59, true, (29583/200000)⟩⟩, ⟨.polynomial 10, [19, 91, 102, 94, 76], ⟨259, true, (206551/1000000)⟩⟩]
def state51 : List Endpoint := [⟨259, true, (206551/1000000)⟩, ⟨59, true, (29583/200000)⟩, ⟨145, true, (137369/1000000)⟩, ⟨469, true, (28861/250000)⟩, ⟨146, true, (67993/500000)⟩, ⟨456, true, (94761/1000000)⟩, ⟨389, true, (98851/1000000)⟩, ⟨358, true, (27697/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 12, [97, 12, 7, 2, 82], ⟨158, true, (354961/1000000)⟩⟩, ⟨.polynomial 13, [16, 93, 98, 96, 78], ⟨359, true, (128377/500000)⟩⟩, ⟨.polynomial 14, [14, 94, 97, 1, 79], ⟨589, true, (24141/125000)⟩⟩, ⟨.polynomial 78, [103, 95, 16, 5, 55], ⟨149, true, (2494/15625)⟩⟩, ⟨.polynomial 79, [104, 94, 100, 8, 52], ⟨147, true, (128943/1000000)⟩⟩, ⟨.polynomial 103, [117, 59, 116, 24, 45], ⟨27, true, (142533/1000000)⟩⟩, ⟨.polynomial 113, [118, 50, 117, 20, 46], ⟨37, true, (16263/100000)⟩⟩, ⟨.polynomial 80, [119, 50, 118, 18, 47], ⟨78, true, (8041/50000)⟩⟩]
def state52 : List Endpoint := [⟨78, true, (8041/50000)⟩, ⟨37, true, (16263/100000)⟩, ⟨27, true, (142533/1000000)⟩, ⟨147, true, (128943/1000000)⟩, ⟨149, true, (2494/15625)⟩, ⟨589, true, (24141/125000)⟩, ⟨359, true, (128377/500000)⟩, ⟨158, true, (354961/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 114, [99, 72, 66, 32, 64, 121, 93], ⟨256, true, (151113/1000000)⟩⟩, ⟨.polynomial 115, [64, 10, 77, 120, 110, 31, 97], ⟨789, true, (63157/500000)⟩⟩, ⟨.polynomial 82, [102, 122, 6, 121, 105, 119, 87], ⟨79, true, (1313/12500)⟩⟩, ⟨.polynomial 119, [39, 70, 32, 117, 74, 69, 85], ⟨289, true, (23513/125000)⟩⟩, ⟨.polynomial 120, [112, 103, 21, 17, 110, 51, 91], ⟨356, true, (123441/1000000)⟩⟩, ⟨.polynomial 28, [77, 104, 117, 35, 126, 69, 93], ⟨26, true, (56003/200000)⟩⟩, ⟨.polynomial 32, [39, 105, 38, 55, 129, 107, 96], ⟨68, true, (34733/125000)⟩⟩, ⟨.polynomial 33, [17, 56, 112, 108, 115, 106, 97], ⟨168, true, (34231/125000)⟩⟩]
def state53 : List Endpoint := [⟨168, true, (34231/125000)⟩, ⟨68, true, (34733/125000)⟩, ⟨26, true, (56003/200000)⟩, ⟨356, true, (123441/1000000)⟩, ⟨289, true, (23513/125000)⟩, ⟨79, true, (1313/12500)⟩, ⟨789, true, (63157/500000)⟩, ⟨256, true, (151113/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨168, true, (34231/125000)⟩, ⟨68, true, (34733/125000)⟩, ⟨26, true, (56003/200000)⟩, ⟨356, true, (123441/1000000)⟩, ⟨289, true, (23513/125000)⟩, ⟨79, true, (1313/12500)⟩, ⟨789, true, (63157/500000)⟩, ⟨256, true, (151113/1000000)⟩, ⟨78, true, (8041/50000)⟩, ⟨37, true, (16263/100000)⟩, ⟨27, true, (142533/1000000)⟩, ⟨147, true, (128943/1000000)⟩, ⟨149, true, (2494/15625)⟩, ⟨589, true, (24141/125000)⟩, ⟨359, true, (128377/500000)⟩, ⟨259, true, (206551/1000000)⟩, ⟨145, true, (137369/1000000)⟩, ⟨469, true, (28861/250000)⟩, ⟨456, true, (94761/1000000)⟩, ⟨389, true, (98851/1000000)⟩, ⟨235, true, (120263/1000000)⟩, ⟨138, true, (30677/250000)⟩, ⟨234, true, (123679/1000000)⟩, ⟨458, true, (280493/1000000)⟩, ⟨347, true, (48083/125000)⟩, ⟨345, true, (310159/1000000)⟩, ⟨129, true, (61593/200000)⟩, ⟨126, true, (390363/1000000)⟩, ⟨247, true, (390363/1000000)⟩, ⟨45, true, (183523/500000)⟩, ⟨34, true, (95507/200000)⟩, ⟨369, true, (21093/100000)⟩, ⟨368, false, (283869/1000000)⟩, ⟨367, true, (24833/125000)⟩, ⟨346, false, (43387/200000)⟩, ⟨269, true, (251871/1000000)⟩, ⟨579, true, (122741/1000000)⟩, ⟨157, true, (11109/100000)⟩, ⟨478, false, (588699/1000000)⟩, ⟨347, false, (629487/1000000)⟩, ⟨578, true, (121783/500000)⟩, ⟨179, true, (24393/200000)⟩, ⟨136, false, (18707/31250)⟩, ⟨236, false, (96989/200000)⟩, ⟨68, false, (532333/1000000)⟩, ⟨56, false, (291831/500000)⟩, ⟨135, false, (690209/1000000)⟩, ⟨123, true, (60687/500000)⟩, ⟨479, true, (99993/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 24, 25, 26, 28, 30, 31, 32, 33, 35, 40, 41, 44, 45, 46, 47, 48, 50, 51, 52, 54, 59, 61, 64, 65, 66, 67, 68, 69, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 88, [67, 68, 12, 66, 70, 0, 52], ⟨689, true, (160003/1000000)⟩⟩, ⟨.polynomial 36, [23, 42, 76, 77, 48, 49, 59], ⟨379, true, (5927/50000)⟩⟩, ⟨.polynomial 89, [27, 43, 18, 0, 77, 38, 48], ⟨479, true, (100907/500000)⟩⟩, ⟨.polynomial 37, [5, 90, 81], ⟨24, true, (93203/200000)⟩⟩, ⟨.polynomial 116, [13, 9, 2], ⟨39, true, (38621/100000)⟩⟩, ⟨.polynomial 41, [91, 88, 16], ⟨14, true, (314943/1000000)⟩⟩, ⟨.polynomial 90, [92, 11, 3], ⟨49, true, (199927/500000)⟩⟩, ⟨.polynomial 91, [92, 15, 47], ⟨58, true, (248693/500000)⟩⟩]
def state54 : List Endpoint := [⟨58, true, (248693/500000)⟩, ⟨49, true, (199927/500000)⟩, ⟨14, true, (314943/1000000)⟩, ⟨39, true, (38621/100000)⟩, ⟨24, true, (93203/200000)⟩, ⟨479, true, (100907/500000)⟩, ⟨379, true, (5927/50000)⟩, ⟨689, true, (160003/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 92, [51, 86, 42], ⟨234, false, (7611/12500)⟩⟩, ⟨.polynomial 43, [87, 16, 27], ⟨245, true, (169437/500000)⟩⟩, ⟨.polynomial 104, [88, 45, 27], ⟨249, true, (92063/200000)⟩⟩, ⟨.polynomial 46, [85, 14, 29], ⟨345, true, (155601/500000)⟩⟩, ⟨.polynomial 93, [69, 62, 35], ⟨358, false, (216931/500000)⟩⟩, ⟨.polynomial 95, [87, 44, 30], ⟨349, true, (209687/500000)⟩⟩, ⟨.polynomial 105, [56, 46, 14], ⟨138, false, (121729/200000)⟩⟩, ⟨.polynomial 117, [33, 70, 81], ⟨468, false, (49709/250000)⟩⟩]
def state55 : List Endpoint := [⟨468, false, (49709/250000)⟩, ⟨138, false, (121729/200000)⟩, ⟨349, true, (209687/500000)⟩, ⟨358, false, (216931/500000)⟩, ⟨345, true, (155601/500000)⟩, ⟨249, true, (92063/200000)⟩, ⟨245, true, (169437/500000)⟩, ⟨234, false, (7611/12500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 106, [18, 60], ⟨28, true, (26861/200000)⟩⟩, ⟨.polynomial 52, [18, 70], ⟨268, true, (140969/1000000)⟩⟩, ⟨.polynomial 96, [102, 63], ⟨15, true, (119819/1000000)⟩⟩, ⟨.polynomial 55, [9, 74], ⟨258, true, (210811/1000000)⟩⟩, ⟨.polynomial 97, [48, 58], ⟨278, true, (165723/1000000)⟩⟩, ⟨.polynomial 57, [49, 80], ⟨257, true, (139889/1000000)⟩⟩, ⟨.polynomial 59, [44], ⟨123, true, (123679/1000000)⟩⟩, ⟨.polynomial 98, [4], ⟨13, true, (119819/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (119819/1000000)⟩, ⟨123, true, (123679/1000000)⟩, ⟨257, true, (139889/1000000)⟩, ⟨278, true, (165723/1000000)⟩, ⟨258, true, (210811/1000000)⟩, ⟨15, true, (119819/1000000)⟩, ⟨268, true, (140969/1000000)⟩, ⟨28, true, (26861/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [40], ⟨134, false, (862631/1000000)⟩⟩, ⟨.polynomial 61, [13], ⟨135, false, (344399/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [90, 104, 113, 28, 89, 87], ⟨56, false, (291683/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [91, 105, 114, 29, 10, 87], ⟨68, false, (531907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [92, 106, 115, 30, 79, 19], ⟨236, false, (119577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [93, 107, 116, 31, 5, 6, 4], ⟨136, false, (597277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [94, 108, 117, 32, 59, 20], ⟨456, true, (19029/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [95, 109, 118, 33, 25, 110], ⟨146, true, (135987/1000000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (135987/1000000)⟩, ⟨456, true, (19029/200000)⟩, ⟨136, false, (597277/1000000)⟩, ⟨236, false, (119577/250000)⟩, ⟨68, false, (531907/1000000)⟩, ⟨56, false, (291683/500000)⟩, ⟨135, false, (344399/500000)⟩, ⟨134, false, (862631/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [96, 110, 119, 34, 25, 21], ⟨469, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [96, 11, 118, 43, 115, 59, 100], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [96, 110, 39, 44, 123, 54, 48], ⟨357, true, (110487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [97, 111, 40, 45, 64, 25, 105], ⟨457, true, (182149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [98, 112, 41, 46, 28, 16, 49], ⟨578, true, (49103/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [99, 113, 42, 47, 38, 19, 36], ⟨678, true, (167801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [96, 6, 65, 116, 118, 111, 59], ⟨368, true, (12019/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [97, 50, 116, 67, 119, 112, 60], ⟨378, true, (106231/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (106231/1000000)⟩, ⟨368, true, (12019/125000)⟩, ⟨678, true, (167801/1000000)⟩, ⟨578, true, (49103/200000)⟩, ⟨457, true, (182149/1000000)⟩, ⟨357, true, (110487/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨469, true, (23187/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨378, true, (106231/1000000)⟩, ⟨368, true, (12019/125000)⟩, ⟨678, true, (167801/1000000)⟩, ⟨578, true, (49103/200000)⟩, ⟨457, true, (182149/1000000)⟩, ⟨357, true, (110487/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨469, true, (23187/200000)⟩, ⟨146, true, (135987/1000000)⟩, ⟨456, true, (19029/200000)⟩, ⟨136, false, (597277/1000000)⟩, ⟨236, false, (119577/250000)⟩, ⟨68, false, (531907/1000000)⟩, ⟨56, false, (291683/500000)⟩, ⟨135, false, (344399/500000)⟩, ⟨134, false, (862631/1000000)⟩, ⟨123, true, (123679/1000000)⟩, ⟨257, true, (139889/1000000)⟩, ⟨278, true, (165723/1000000)⟩, ⟨258, true, (210811/1000000)⟩, ⟨15, true, (119819/1000000)⟩, ⟨268, true, (140969/1000000)⟩, ⟨28, true, (26861/200000)⟩, ⟨468, false, (49709/250000)⟩, ⟨138, false, (121729/200000)⟩, ⟨349, true, (209687/500000)⟩, ⟨358, false, (216931/500000)⟩, ⟨249, true, (92063/200000)⟩, ⟨234, false, (7611/12500)⟩, ⟨49, true, (199927/500000)⟩, ⟨39, true, (38621/100000)⟩, ⟨24, true, (93203/200000)⟩, ⟨479, true, (100907/500000)⟩, ⟨379, true, (5927/50000)⟩, ⟨168, true, (34231/125000)⟩, ⟨356, true, (123441/1000000)⟩, ⟨289, true, (23513/125000)⟩, ⟨79, true, (1313/12500)⟩, ⟨789, true, (63157/500000)⟩, ⟨256, true, (151113/1000000)⟩, ⟨78, true, (8041/50000)⟩, ⟨147, true, (128943/1000000)⟩, ⟨149, true, (2494/15625)⟩, ⟨359, true, (128377/500000)⟩, ⟨259, true, (206551/1000000)⟩, ⟨145, true, (137369/1000000)⟩, ⟨389, true, (98851/1000000)⟩, ⟨234, true, (123679/1000000)⟩, ⟨347, true, (48083/125000)⟩, ⟨247, true, (390363/1000000)⟩, ⟨34, true, (95507/200000)⟩, ⟨367, true, (24833/125000)⟩, ⟨346, false, (43387/200000)⟩, ⟨579, true, (122741/1000000)⟩, ⟨157, true, (11109/100000)⟩, ⟨347, false, (629487/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 40, 43, 44, 45, 46, 47, 48, 51, 52, 54, 55, 56, 59, 62, 64, 68, 70, 73, 74, 76, 77, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [15, 41, 78, 48, 16, 85], ⟨127, true, (93307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 42, 79, 49, 65, 60], ⟨457, false, (172063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [57, 78, 53, 83, 81, 47, 56], ⟨156, true, (181959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [58, 79, 54, 84, 46, 80, 56], ⟨569, true, (60793/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [14, 76, 55, 82, 19, 56], ⟨347, false, (25111/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 77, 56, 83, 87, 13], ⟨147, true, (64617/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [16, 78, 57, 84, 63, 67, 29], ⟨478, false, (588229/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 79, 58, 85, 86, 4], ⟨157, true, (5579/50000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (5579/50000)⟩, ⟨478, false, (588229/1000000)⟩, ⟨147, true, (64617/500000)⟩, ⟨347, false, (25111/40000)⟩, ⟨569, true, (60793/500000)⟩, ⟨156, true, (181959/1000000)⟩, ⟨457, false, (172063/500000)⟩, ⟨127, true, (93307/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 80, 59, 86, 51, 82, 4], ⟨579, true, (30737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [71, 82, 84, 18, 59, 104, 103], ⟨36, true, (291683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [72, 83, 85, 19, 59, 27, 28], ⟨267, true, (206501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [73, 84, 86, 20, 38, 55, 47], ⟨269, true, (32253/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [74, 85, 87, 21, 76, 92], ⟨346, false, (215993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [75, 86, 88, 22, 61, 18, 13], ⟨367, true, (200813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [76, 87, 89, 23, 71, 40], ⟨368, false, (56523/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [77, 88, 90, 24, 40, 58, 61], ⟨369, true, (213941/1000000)⟩⟩]
def state60 : List Endpoint := [⟨369, true, (213941/1000000)⟩, ⟨368, false, (56523/200000)⟩, ⟨367, true, (200813/1000000)⟩, ⟨346, false, (215993/1000000)⟩, ⟨269, true, (32253/125000)⟩, ⟨267, true, (206501/1000000)⟩, ⟨36, true, (291683/1000000)⟩, ⟨579, true, (30737/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [78, 89, 91, 25, 48, 7, 54], ⟨679, true, (35687/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [78, 51, 92, 25, 64, 33, 103], ⟨236, true, (53973/500000)⟩⟩, ⟨.polynomial 65, [8, 111, 99], ⟨34, true, (477683/1000000)⟩⟩, ⟨.polynomial 66, [111, 110, 23], ⟨45, true, (368149/1000000)⟩⟩, ⟨.polynomial 67, [112, 109, 14], ⟨14, true, (157617/500000)⟩⟩, ⟨.polynomial 99, [112, 61, 24], ⟨58, true, (99867/200000)⟩⟩, ⟨.polynomial 118, [109, 59, 5], ⟨69, true, (85197/250000)⟩⟩, ⟨.polynomial 108, [107, 62, 32], ⟨245, true, (169629/500000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (169629/500000)⟩, ⟨69, true, (85197/250000)⟩, ⟨58, true, (99867/200000)⟩, ⟨14, true, (157617/500000)⟩, ⟨45, true, (368149/1000000)⟩, ⟨34, true, (477683/1000000)⟩, ⟨236, true, (53973/500000)⟩, ⟨679, true, (35687/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 68, [108, 13, 100], ⟨247, true, (392501/1000000)⟩⟩, ⟨.polynomial 100, [109, 13, 32], ⟨249, true, (466959/1000000)⟩⟩, ⟨.polynomial 121, [43, 25, 18], ⟨125, true, (43097/125000)⟩⟩, ⟨.polynomial 110, [108, 62, 36], ⟨345, true, (155793/500000)⟩⟩, ⟨.polynomial 70, [109, 14, 104], ⟨347, true, (386813/1000000)⟩⟩, ⟨.polynomial 72, [107, 62, 35], ⟨139, true, (333513/1000000)⟩⟩, ⟨.polynomial 2, [39, 105, 103], ⟨458, true, (56229/200000)⟩⟩, ⟨.polynomial 74, [107, 106, 33], ⟨478, true, (353801/1000000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (353801/1000000)⟩, ⟨458, true, (56229/200000)⟩, ⟨139, true, (333513/1000000)⟩, ⟨347, true, (386813/1000000)⟩, ⟨345, true, (155793/500000)⟩, ⟨125, true, (43097/125000)⟩, ⟨249, true, (466959/1000000)⟩, ⟨247, true, (392501/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨478, true, (353801/1000000)⟩, ⟨458, true, (56229/200000)⟩, ⟨139, true, (333513/1000000)⟩, ⟨347, true, (386813/1000000)⟩, ⟨345, true, (155793/500000)⟩, ⟨125, true, (43097/125000)⟩, ⟨249, true, (466959/1000000)⟩, ⟨247, true, (392501/1000000)⟩, ⟨245, true, (169629/500000)⟩, ⟨69, true, (85197/250000)⟩, ⟨58, true, (99867/200000)⟩, ⟨14, true, (157617/500000)⟩, ⟨45, true, (368149/1000000)⟩, ⟨34, true, (477683/1000000)⟩, ⟨236, true, (53973/500000)⟩, ⟨369, true, (213941/1000000)⟩, ⟨368, false, (56523/200000)⟩, ⟨367, true, (200813/1000000)⟩, ⟨346, false, (215993/1000000)⟩, ⟨269, true, (32253/125000)⟩, ⟨267, true, (206501/1000000)⟩, ⟨36, true, (291683/1000000)⟩, ⟨579, true, (30737/250000)⟩, ⟨157, true, (5579/50000)⟩, ⟨478, false, (588229/1000000)⟩, ⟨147, true, (64617/500000)⟩, ⟨347, false, (25111/40000)⟩, ⟨156, true, (181959/1000000)⟩, ⟨457, false, (172063/500000)⟩, ⟨368, true, (12019/125000)⟩, ⟨578, true, (49103/200000)⟩, ⟨357, true, (110487/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨136, false, (597277/1000000)⟩, ⟨236, false, (119577/250000)⟩, ⟨68, false, (531907/1000000)⟩, ⟨56, false, (291683/500000)⟩, ⟨135, false, (344399/500000)⟩, ⟨134, false, (862631/1000000)⟩, ⟨123, true, (123679/1000000)⟩, ⟨257, true, (139889/1000000)⟩, ⟨278, true, (165723/1000000)⟩, ⟨258, true, (210811/1000000)⟩, ⟨15, true, (119819/1000000)⟩, ⟨268, true, (140969/1000000)⟩, ⟨28, true, (26861/200000)⟩, ⟨138, false, (121729/200000)⟩, ⟨234, false, (7611/12500)⟩, ⟨49, true, (199927/500000)⟩, ⟨39, true, (38621/100000)⟩, ⟨24, true, (93203/200000)⟩, ⟨479, true, (100907/500000)⟩, ⟨356, true, (123441/1000000)⟩, ⟨289, true, (23513/125000)⟩, ⟨149, true, (2494/15625)⟩, ⟨359, true, (128377/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 35, 37, 38, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 60, 61, 62, 63, 64, 67, 68, 74, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 5, [39, 80, 85, 81, 46], ⟨234, true, (6247/50000)⟩⟩, ⟨.polynomial 5, [40, 81, 86, 82, 48], ⟨138, true, (124891/1000000)⟩⟩, ⟨.polynomial 75, [41, 54, 16, 81, 35], ⟨235, true, (122187/1000000)⟩⟩, ⟨.polynomial 76, [82, 32, 55, 1, 36], ⟨358, true, (2797/25000)⟩⟩, ⟨.polynomial 111, [0, 6, 59, 2, 41], ⟨389, true, (4029/40000)⟩⟩, ⟨.polynomial 112, [17, 88, 97, 13, 76], ⟨456, true, (47673/500000)⟩⟩, ⟨.polynomial 6, [17, 89, 98, 90, 77], ⟨146, true, (136027/1000000)⟩⟩, ⟨.polynomial 101, [99, 13, 55, 90, 78], ⟨469, true, (116831/1000000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (116831/1000000)⟩, ⟨146, true, (136027/1000000)⟩, ⟨456, true, (47673/500000)⟩, ⟨389, true, (4029/40000)⟩, ⟨358, true, (2797/25000)⟩, ⟨235, true, (122187/1000000)⟩, ⟨138, true, (124891/1000000)⟩, ⟨234, true, (6247/50000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 122, [7, 1, 91, 89, 73], ⟨346, true, (46513/500000)⟩⟩, ⟨.polynomial 102, [13, 63, 90, 86, 72], ⟨145, true, (138389/1000000)⟩⟩, ⟨.polynomial 77, [22, 84, 53, 87, 69], ⟨59, true, (9269/62500)⟩⟩, ⟨.polynomial 10, [19, 85, 16, 88, 70], ⟨259, true, (51973/250000)⟩⟩, ⟨.polynomial 12, [91, 13, 8, 2, 76], ⟨158, true, (178139/500000)⟩⟩, ⟨.polynomial 13, [17, 87, 92, 90, 72], ⟨359, true, (257187/1000000)⟩⟩, ⟨.polynomial 14, [15, 88, 91, 1, 73], ⟨589, true, (96863/500000)⟩⟩, ⟨.polynomial 123, [54, 40, 99, 93, 53], ⟨127, true, (23337/250000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (23337/250000)⟩, ⟨589, true, (96863/500000)⟩, ⟨359, true, (257187/1000000)⟩, ⟨158, true, (178139/500000)⟩, ⟨259, true, (51973/250000)⟩, ⟨59, true, (9269/62500)⟩, ⟨145, true, (138389/1000000)⟩, ⟨346, true, (46513/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 78, [97, 90, 18, 6, 53], ⟨149, true, (160709/1000000)⟩⟩, ⟨.polynomial 79, [98, 89, 95, 10, 50], ⟨147, true, (3231/25000)⟩⟩, ⟨.polynomial 103, [109, 58, 108, 25, 46], ⟨27, true, (71939/500000)⟩⟩, ⟨.polynomial 113, [110, 50, 109, 22, 47], ⟨37, true, (82127/500000)⟩⟩, ⟨.polynomial 80, [111, 50, 110, 20, 48], ⟨78, true, (32393/200000)⟩⟩, ⟨.polynomial 114, [94, 71, 65, 33, 63, 113, 88], ⟨256, true, (30503/200000)⟩⟩, ⟨.polynomial 115, [63, 11, 75, 112, 104, 32, 92], ⟨789, true, (64137/500000)⟩⟩, ⟨.polynomial 82, [97, 114, 6, 113, 100, 111, 82], ⟨79, true, (26343/250000)⟩⟩]
def state65 : List Endpoint := [⟨79, true, (26343/250000)⟩, ⟨789, true, (64137/500000)⟩, ⟨256, true, (30503/200000)⟩, ⟨78, true, (32393/200000)⟩, ⟨37, true, (82127/500000)⟩, ⟨27, true, (71939/500000)⟩, ⟨147, true, (3231/25000)⟩, ⟨149, true, (160709/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 119, [39, 69, 33, 109, 73, 68, 80], ⟨289, true, (191779/1000000)⟩⟩, ⟨.polynomial 120, [106, 98, 23, 19, 105, 52, 86], ⟨356, true, (62001/500000)⟩⟩, ⟨.polynomial 28, [76, 99, 109, 36, 118, 68, 88], ⟨26, true, (141469/500000)⟩⟩, ⟨.polynomial 32, [40, 100, 39, 56, 121, 102, 91], ⟨68, true, (139163/500000)⟩⟩, ⟨.polynomial 33, [18, 57, 107, 103, 109, 101, 92], ⟨168, true, (54827/200000)⟩⟩, ⟨.polynomial 88, [103, 104, 12, 102, 106, 0, 88], ⟨689, true, (160423/1000000)⟩⟩, ⟨.polynomial 36, [29, 62, 111, 112, 69, 81, 95], ⟨379, true, (239/2000)⟩⟩, ⟨.polynomial 89, [35, 63, 21, 0, 112, 53, 68], ⟨479, true, (203061/1000000)⟩⟩]
def state66 : List Endpoint := [⟨479, true, (203061/1000000)⟩, ⟨379, true, (239/2000)⟩, ⟨689, true, (160423/1000000)⟩, ⟨168, true, (54827/200000)⟩, ⟨68, true, (139163/500000)⟩, ⟨26, true, (141469/500000)⟩, ⟨356, true, (62001/500000)⟩, ⟨289, true, (191779/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨479, true, (203061/1000000)⟩, ⟨379, true, (239/2000)⟩, ⟨689, true, (160423/1000000)⟩, ⟨168, true, (54827/200000)⟩, ⟨68, true, (139163/500000)⟩, ⟨26, true, (141469/500000)⟩, ⟨356, true, (62001/500000)⟩, ⟨289, true, (191779/1000000)⟩, ⟨79, true, (26343/250000)⟩, ⟨789, true, (64137/500000)⟩, ⟨256, true, (30503/200000)⟩, ⟨78, true, (32393/200000)⟩, ⟨37, true, (82127/500000)⟩, ⟨27, true, (71939/500000)⟩, ⟨147, true, (3231/25000)⟩, ⟨149, true, (160709/1000000)⟩, ⟨127, true, (23337/250000)⟩, ⟨589, true, (96863/500000)⟩, ⟨359, true, (257187/1000000)⟩, ⟨259, true, (51973/250000)⟩, ⟨145, true, (138389/1000000)⟩, ⟨346, true, (46513/500000)⟩, ⟨469, true, (116831/1000000)⟩, ⟨456, true, (47673/500000)⟩, ⟨389, true, (4029/40000)⟩, ⟨235, true, (122187/1000000)⟩, ⟨138, true, (124891/1000000)⟩, ⟨234, true, (6247/50000)⟩, ⟨458, true, (56229/200000)⟩, ⟨247, true, (392501/1000000)⟩, ⟨45, true, (368149/1000000)⟩, ⟨369, true, (213941/1000000)⟩, ⟨368, false, (56523/200000)⟩, ⟨367, true, (200813/1000000)⟩, ⟨346, false, (215993/1000000)⟩, ⟨269, true, (32253/125000)⟩, ⟨267, true, (206501/1000000)⟩, ⟨36, true, (291683/1000000)⟩, ⟨579, true, (30737/250000)⟩, ⟨157, true, (5579/50000)⟩, ⟨478, false, (588229/1000000)⟩, ⟨347, false, (25111/40000)⟩, ⟨578, true, (49103/200000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨136, false, (597277/1000000)⟩, ⟨236, false, (119577/250000)⟩, ⟨68, false, (531907/1000000)⟩, ⟨56, false, (291683/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 29, 30, 31, 33, 39, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 62, 64, 65, 66, 67, 68, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 37, [5, 84, 75], ⟨24, true, (234469/500000)⟩⟩, ⟨.polynomial 39, [38, 85, 22], ⟨34, true, (477709/1000000)⟩⟩, ⟨.polynomial 116, [14, 10, 3], ⟨39, true, (194563/500000)⟩⟩, ⟨.polynomial 41, [86, 83, 17], ⟨14, true, (7881/25000)⟩⟩, ⟨.polynomial 90, [87, 12, 4], ⟨49, true, (401433/1000000)⟩⟩, ⟨.polynomial 91, [87, 16, 47], ⟨58, true, (1564/3125)⟩⟩, ⟨.polynomial 92, [51, 81, 40], ⟨234, false, (601301/1000000)⟩⟩, ⟨.polynomial 43, [82, 17, 30], ⟨245, true, (340861/1000000)⟩⟩]
def state67 : List Endpoint := [⟨245, true, (340861/1000000)⟩, ⟨234, false, (601301/1000000)⟩, ⟨58, true, (1564/3125)⟩, ⟨49, true, (401433/1000000)⟩, ⟨14, true, (7881/25000)⟩, ⟨39, true, (194563/500000)⟩, ⟨34, true, (477709/1000000)⟩, ⟨24, true, (234469/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 104, [83, 43, 30], ⟨249, true, (93571/200000)⟩⟩, ⟨.polynomial 45, [25, 45, 73], ⟨126, true, (392849/1000000)⟩⟩, ⟨.polynomial 124, [26, 84, 53], ⟨129, true, (308321/1000000)⟩⟩, ⟨.polynomial 46, [32, 17, 34], ⟨345, true, (156187/500000)⟩⟩, ⟨.polynomial 93, [68, 61, 40], ⟨358, false, (43321/100000)⟩⟩, ⟨.polynomial 47, [34, 46, 81], ⟨347, true, (386839/1000000)⟩⟩, ⟨.polynomial 95, [35, 45, 36], ⟨349, true, (211899/500000)⟩⟩, ⟨.polynomial 105, [59, 47, 18], ⟨138, false, (605757/1000000)⟩⟩]
def state68 : List Endpoint := [⟨138, false, (605757/1000000)⟩, ⟨349, true, (211899/500000)⟩, ⟨347, true, (386839/1000000)⟩, ⟨358, false, (43321/100000)⟩, ⟨345, true, (156187/500000)⟩, ⟨129, true, (308321/1000000)⟩, ⟨126, true, (392849/1000000)⟩, ⟨249, true, (93571/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 117, [39, 70, 81], ⟨468, false, (198251/1000000)⟩⟩, ⟨.polynomial 106, [22, 63], ⟨28, true, (8489/62500)⟩⟩, ⟨.polynomial 52, [22, 70], ⟨268, true, (141203/1000000)⟩⟩, ⟨.polynomial 96, [100, 66], ⟨15, true, (1199/10000)⟩⟩, ⟨.polynomial 55, [12, 74], ⟨258, true, (212047/1000000)⟩⟩, ⟨.polynomial 97, [50, 61], ⟨278, true, (166811/1000000)⟩⟩, ⟨.polynomial 57, [51, 80], ⟨257, true, (28131/200000)⟩⟩, ⟨.polynomial 59, [50], ⟨123, true, (6247/50000)⟩⟩]
def state69 : List Endpoint := [⟨123, true, (6247/50000)⟩, ⟨257, true, (28131/200000)⟩, ⟨278, true, (166811/1000000)⟩, ⟨258, true, (212047/1000000)⟩, ⟨15, true, (1199/10000)⟩, ⟨268, true, (141203/1000000)⟩, ⟨28, true, (8489/62500)⟩, ⟨468, false, (198251/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [4], ⟨13, true, (1199/10000)⟩⟩, ⟨.polynomial 60, [45], ⟨134, false, (861611/1000000)⟩⟩, ⟨.polynomial 61, [14], ⟨135, false, (343813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [90, 102, 111, 32, 89, 87], ⟨56, false, (583223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [91, 103, 112, 33, 10, 87], ⟨68, false, (265851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [92, 104, 113, 34, 79, 22], ⟨236, false, (472773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [93, 105, 114, 35, 5, 6, 4], ⟨136, false, (596351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [94, 106, 115, 36, 61, 23], ⟨456, true, (47781/500000)⟩⟩]
def state70 : List Endpoint := [⟨456, true, (47781/500000)⟩, ⟨136, false, (596351/1000000)⟩, ⟨236, false, (472773/1000000)⟩, ⟨68, false, (265851/500000)⟩, ⟨56, false, (583223/1000000)⟩, ⟨135, false, (343813/500000)⟩, ⟨134, false, (861611/1000000)⟩, ⟨13, true, (1199/10000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [95, 107, 116, 37, 28, 108], ⟨146, true, (34007/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [96, 108, 117, 38, 28, 24], ⟨469, true, (29291/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [96, 11, 116, 47, 113, 23, 100], ⟨179, true, (122021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [96, 109, 43, 48, 121, 60, 53], ⟨357, true, (222533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [97, 110, 44, 49, 66, 28, 105], ⟨457, true, (182833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [98, 111, 45, 50, 31, 16, 54], ⟨578, true, (61661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [99, 112, 46, 51, 42, 19, 40], ⟨678, true, (168163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [96, 6, 29, 114, 116, 111, 65], ⟨368, true, (96383/1000000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (96383/1000000)⟩, ⟨678, true, (168163/1000000)⟩, ⟨578, true, (61661/250000)⟩, ⟨457, true, (182833/1000000)⟩, ⟨357, true, (222533/1000000)⟩, ⟨179, true, (122021/1000000)⟩, ⟨469, true, (29291/250000)⟩, ⟨146, true, (34007/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [97, 54, 56, 69, 117, 112, 66], ⟨378, true, (107281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [15, 55, 111, 27, 17, 117], ⟨127, true, (93649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 56, 112, 28, 98, 93], ⟨457, false, (17179/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [84, 111, 76, 64, 114, 63, 82], ⟨156, true, (182829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [85, 112, 77, 65, 62, 113, 82], ⟨569, true, (761/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [14, 109, 78, 115, 19, 79], ⟨347, false, (313281/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 110, 79, 116, 119, 13], ⟨147, true, (129441/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [16, 111, 80, 117, 96, 100, 30], ⟨478, false, (293941/500000)⟩⟩]
def state72 : List Endpoint := [⟨478, false, (293941/500000)⟩, ⟨147, true, (129441/1000000)⟩, ⟨347, false, (313281/500000)⟩, ⟨569, true, (761/6250)⟩, ⟨156, true, (182829/1000000)⟩, ⟨457, false, (17179/50000)⟩, ⟨127, true, (93649/1000000)⟩, ⟨378, true, (107281/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨478, false, (293941/500000)⟩, ⟨147, true, (129441/1000000)⟩, ⟨347, false, (313281/500000)⟩, ⟨569, true, (761/6250)⟩, ⟨156, true, (182829/1000000)⟩, ⟨457, false, (17179/50000)⟩, ⟨127, true, (93649/1000000)⟩, ⟨378, true, (107281/1000000)⟩, ⟨368, true, (96383/1000000)⟩, ⟨678, true, (168163/1000000)⟩, ⟨578, true, (61661/250000)⟩, ⟨457, true, (182833/1000000)⟩, ⟨357, true, (222533/1000000)⟩, ⟨179, true, (122021/1000000)⟩, ⟨469, true, (29291/250000)⟩, ⟨146, true, (34007/250000)⟩, ⟨456, true, (47781/500000)⟩, ⟨136, false, (596351/1000000)⟩, ⟨236, false, (472773/1000000)⟩, ⟨68, false, (265851/500000)⟩, ⟨56, false, (583223/1000000)⟩, ⟨135, false, (343813/500000)⟩, ⟨134, false, (861611/1000000)⟩, ⟨123, true, (6247/50000)⟩, ⟨257, true, (28131/200000)⟩, ⟨278, true, (166811/1000000)⟩, ⟨258, true, (212047/1000000)⟩, ⟨15, true, (1199/10000)⟩, ⟨268, true, (141203/1000000)⟩, ⟨28, true, (8489/62500)⟩, ⟨138, false, (605757/1000000)⟩, ⟨349, true, (211899/500000)⟩, ⟨347, true, (386839/1000000)⟩, ⟨358, false, (43321/100000)⟩, ⟨249, true, (93571/200000)⟩, ⟨234, false, (601301/1000000)⟩, ⟨49, true, (401433/1000000)⟩, ⟨39, true, (194563/500000)⟩, ⟨34, true, (477709/1000000)⟩, ⟨24, true, (234469/500000)⟩, ⟨479, true, (203061/1000000)⟩, ⟨379, true, (239/2000)⟩, ⟨168, true, (54827/200000)⟩, ⟨356, true, (62001/500000)⟩, ⟨289, true, (191779/1000000)⟩, ⟨79, true, (26343/250000)⟩, ⟨789, true, (64137/500000)⟩, ⟨256, true, (30503/200000)⟩, ⟨78, true, (32393/200000)⟩, ⟨149, true, (160709/1000000)⟩, ⟨359, true, (257187/1000000)⟩, ⟨259, true, (51973/250000)⟩, ⟨346, true, (46513/500000)⟩, ⟨389, true, (4029/40000)⟩, ⟨234, true, (6247/50000)⟩, ⟨247, true, (392501/1000000)⟩, ⟨367, true, (200813/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 39, 41, 43, 45, 46, 47, 48, 49, 51, 54, 55, 56, 57, 58, 59, 63, 66, 67, 69, 72, 75, 77, 81, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 73, 56, 79, 80, 4], ⟨157, true, (6993/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 74, 57, 80, 51, 76, 4], ⟨579, true, (123089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [65, 76, 78, 18, 40, 97, 96], ⟨36, true, (11669/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [66, 77, 79, 19, 58, 27, 28], ⟨267, true, (25963/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [67, 78, 80, 20, 38, 55, 48], ⟨269, true, (65517/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [68, 79, 81, 21, 70, 86], ⟨346, false, (215391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [69, 80, 82, 22, 38, 18, 13], ⟨367, true, (12641/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [70, 81, 83, 23, 65, 40], ⟨368, false, (281813/1000000)⟩⟩]
def state73 : List Endpoint := [⟨368, false, (281813/1000000)⟩, ⟨367, true, (12641/62500)⟩, ⟨346, false, (215391/1000000)⟩, ⟨269, true, (65517/250000)⟩, ⟨267, true, (25963/125000)⟩, ⟨36, true, (11669/40000)⟩, ⟨579, true, (123089/1000000)⟩, ⟨157, true, (6993/62500)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [71, 82, 84, 24, 39, 58, 61], ⟨369, true, (108041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [72, 83, 85, 25, 49, 7, 55], ⟨679, true, (17951/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [72, 52, 86, 25, 64, 33, 96], ⟨236, true, (108573/1000000)⟩⟩, ⟨.polynomial 65, [8, 104, 63], ⟨34, true, (477751/1000000)⟩⟩, ⟨.polynomial 66, [104, 103, 23], ⟨45, true, (368833/1000000)⟩⟩, ⟨.polynomial 67, [105, 102, 14], ⟨14, true, (315441/1000000)⟩⟩, ⟨.polynomial 99, [105, 62, 24], ⟨58, true, (501609/1000000)⟩⟩, ⟨.polynomial 118, [102, 60, 5], ⟨69, true, (17099/50000)⟩⟩]
def state74 : List Endpoint := [⟨69, true, (17099/50000)⟩, ⟨58, true, (501609/1000000)⟩, ⟨14, true, (315441/1000000)⟩, ⟨45, true, (368833/1000000)⟩, ⟨34, true, (477751/1000000)⟩, ⟨236, true, (108573/1000000)⟩, ⟨679, true, (17951/125000)⟩, ⟨369, true, (108041/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 108, [100, 63, 32], ⟨245, true, (341077/1000000)⟩⟩, ⟨.polynomial 68, [101, 13, 94], ⟨247, true, (49213/125000)⟩⟩, ⟨.polynomial 100, [102, 13, 32], ⟨249, true, (59029/125000)⟩⟩, ⟨.polynomial 121, [43, 25, 18], ⟨125, true, (21637/62500)⟩⟩, ⟨.polynomial 110, [72, 63, 36], ⟨345, true, (31259/100000)⟩⟩, ⟨.polynomial 70, [73, 14, 98], ⟨347, true, (194141/500000)⟩⟩, ⟨.polynomial 72, [101, 63, 35], ⟨139, true, (334521/1000000)⟩⟩, ⟨.polynomial 2, [39, 99, 97], ⟨458, true, (140781/500000)⟩⟩]
def state75 : List Endpoint := [⟨458, true, (140781/500000)⟩, ⟨139, true, (334521/1000000)⟩, ⟨347, true, (194141/500000)⟩, ⟨345, true, (31259/100000)⟩, ⟨125, true, (21637/62500)⟩, ⟨249, true, (59029/125000)⟩, ⟨247, true, (49213/125000)⟩, ⟨245, true, (341077/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 74, [101, 100, 33], ⟨478, true, (354163/1000000)⟩⟩, ⟨.polynomial 5, [48, 106, 111, 107, 55], ⟨234, true, (125729/1000000)⟩⟩, ⟨.polynomial 5, [49, 107, 112, 108, 61], ⟨138, true, (126661/1000000)⟩⟩, ⟨.polynomial 75, [50, 70, 16, 107, 44], ⟨235, true, (61659/500000)⟩⟩, ⟨.polynomial 76, [108, 36, 71, 1, 45], ⟨358, true, (112747/1000000)⟩⟩, ⟨.polynomial 111, [0, 6, 79, 2, 50], ⟨389, true, (102223/1000000)⟩⟩, ⟨.polynomial 112, [17, 114, 123, 13, 102], ⟨456, true, (95683/1000000)⟩⟩, ⟨.polynomial 6, [17, 115, 124, 116, 103], ⟨146, true, (27211/200000)⟩⟩]
def state76 : List Endpoint := [⟨146, true, (27211/200000)⟩, ⟨456, true, (95683/1000000)⟩, ⟨389, true, (102223/1000000)⟩, ⟨358, true, (112747/1000000)⟩, ⟨235, true, (61659/500000)⟩, ⟨138, true, (126661/1000000)⟩, ⟨234, true, (125729/1000000)⟩, ⟨478, true, (354163/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨146, true, (27211/200000)⟩, ⟨456, true, (95683/1000000)⟩, ⟨389, true, (102223/1000000)⟩, ⟨358, true, (112747/1000000)⟩, ⟨235, true, (61659/500000)⟩, ⟨138, true, (126661/1000000)⟩, ⟨234, true, (125729/1000000)⟩, ⟨478, true, (354163/1000000)⟩, ⟨458, true, (140781/500000)⟩, ⟨139, true, (334521/1000000)⟩, ⟨347, true, (194141/500000)⟩, ⟨345, true, (31259/100000)⟩, ⟨125, true, (21637/62500)⟩, ⟨249, true, (59029/125000)⟩, ⟨247, true, (49213/125000)⟩, ⟨245, true, (341077/1000000)⟩, ⟨69, true, (17099/50000)⟩, ⟨58, true, (501609/1000000)⟩, ⟨45, true, (368833/1000000)⟩, ⟨34, true, (477751/1000000)⟩, ⟨369, true, (108041/500000)⟩, ⟨368, false, (281813/1000000)⟩, ⟨367, true, (12641/62500)⟩, ⟨346, false, (215391/1000000)⟩, ⟨269, true, (65517/250000)⟩, ⟨267, true, (25963/125000)⟩, ⟨36, true, (11669/40000)⟩, ⟨579, true, (123089/1000000)⟩, ⟨157, true, (6993/62500)⟩, ⟨478, false, (293941/500000)⟩, ⟨147, true, (129441/1000000)⟩, ⟨347, false, (313281/500000)⟩, ⟨156, true, (182829/1000000)⟩, ⟨457, false, (17179/50000)⟩, ⟨368, true, (96383/1000000)⟩, ⟨578, true, (61661/250000)⟩, ⟨357, true, (222533/1000000)⟩, ⟨179, true, (122021/1000000)⟩, ⟨136, false, (596351/1000000)⟩, ⟨236, false, (472773/1000000)⟩, ⟨68, false, (265851/500000)⟩, ⟨56, false, (583223/1000000)⟩, ⟨135, false, (343813/500000)⟩, ⟨134, false, (861611/1000000)⟩, ⟨123, true, (6247/50000)⟩, ⟨257, true, (28131/200000)⟩, ⟨278, true, (166811/1000000)⟩, ⟨258, true, (212047/1000000)⟩, ⟨15, true, (1199/10000)⟩, ⟨268, true, (141203/1000000)⟩, ⟨28, true, (8489/62500)⟩, ⟨49, true, (401433/1000000)⟩, ⟨39, true, (194563/500000)⟩, ⟨24, true, (234469/500000)⟩, ⟨479, true, (203061/1000000)⟩, ⟨289, true, (191779/1000000)⟩, ⟨149, true, (160709/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 42, 44, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 68, 69, 71, 72, 76, 81, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 101, [93, 13, 51, 84, 72], ⟨469, true, (58877/500000)⟩⟩, ⟨.polynomial 122, [7, 1, 85, 83, 67], ⟨346, true, (93153/1000000)⟩⟩, ⟨.polynomial 102, [13, 58, 84, 80, 66], ⟨145, true, (138997/1000000)⟩⟩, ⟨.polynomial 77, [21, 78, 51, 81, 63], ⟨59, true, (18567/125000)⟩⟩, ⟨.polynomial 10, [19, 79, 16, 82, 64], ⟨259, true, (1671/8000)⟩⟩, ⟨.polynomial 12, [85, 13, 8, 2, 70], ⟨158, true, (178581/500000)⟩⟩, ⟨.polynomial 13, [17, 81, 86, 84, 66], ⟨359, true, (257493/1000000)⟩⟩, ⟨.polynomial 14, [15, 82, 85, 1, 67], ⟨589, true, (97061/500000)⟩⟩]
def state77 : List Endpoint := [⟨589, true, (97061/500000)⟩, ⟨359, true, (257493/1000000)⟩, ⟨158, true, (178581/500000)⟩, ⟨259, true, (1671/8000)⟩, ⟨59, true, (18567/125000)⟩, ⟨145, true, (138997/1000000)⟩, ⟨346, true, (93153/1000000)⟩, ⟨469, true, (58877/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 123, [52, 38, 93, 87, 51], ⟨127, true, (46839/500000)⟩⟩, ⟨.polynomial 78, [91, 84, 18, 6, 51], ⟨149, true, (80741/500000)⟩⟩, ⟨.polynomial 79, [92, 83, 89, 10, 48], ⟨147, true, (25889/200000)⟩⟩, ⟨.polynomial 103, [103, 56, 102, 25, 44], ⟨27, true, (144639/1000000)⟩⟩, ⟨.polynomial 113, [104, 48, 103, 22, 45], ⟨37, true, (82667/500000)⟩⟩, ⟨.polynomial 80, [105, 48, 104, 20, 46], ⟨78, true, (81313/500000)⟩⟩, ⟨.polynomial 114, [88, 67, 63, 32, 61, 107, 82], ⟨256, true, (153271/1000000)⟩⟩, ⟨.polynomial 115, [61, 11, 70, 106, 98, 32, 86], ⟨789, true, (25873/200000)⟩⟩]
def state78 : List Endpoint := [⟨789, true, (25873/200000)⟩, ⟨256, true, (153271/1000000)⟩, ⟨78, true, (81313/500000)⟩, ⟨37, true, (82667/500000)⟩, ⟨27, true, (144639/1000000)⟩, ⟨147, true, (25889/200000)⟩, ⟨149, true, (80741/500000)⟩, ⟨127, true, (46839/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 82, [91, 108, 6, 107, 94, 105, 76], ⟨79, true, (105607/1000000)⟩⟩, ⟨.polynomial 119, [37, 67, 33, 103, 69, 66, 74], ⟨289, true, (19383/100000)⟩⟩, ⟨.polynomial 120, [100, 92, 23, 19, 99, 50, 80], ⟨356, true, (12439/100000)⟩⟩, ⟨.polynomial 28, [72, 93, 103, 36, 112, 66, 82], ⟨26, true, (56897/200000)⟩⟩, ⟨.polynomial 32, [39, 94, 38, 54, 115, 96, 85], ⟨68, true, (34833/125000)⟩⟩, ⟨.polynomial 33, [18, 55, 101, 97, 103, 95, 86], ⟨168, true, (27433/100000)⟩⟩, ⟨.polynomial 88, [97, 98, 12, 96, 100, 0, 82], ⟨689, true, (160717/1000000)⟩⟩, ⟨.polynomial 36, [29, 60, 105, 106, 67, 77, 89], ⟨379, true, (24017/200000)⟩⟩]
def state79 : List Endpoint := [⟨379, true, (24017/200000)⟩, ⟨689, true, (160717/1000000)⟩, ⟨168, true, (27433/100000)⟩, ⟨68, true, (34833/125000)⟩, ⟨26, true, (56897/200000)⟩, ⟨356, true, (12439/100000)⟩, ⟨289, true, (19383/100000)⟩, ⟨79, true, (105607/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 89, [35, 61, 21, 0, 106, 51, 66], ⟨479, true, (203973/1000000)⟩⟩, ⟨.polynomial 37, [5, 118, 109], ⟨24, true, (94097/200000)⟩⟩, ⟨.polynomial 39, [52, 119, 24], ⟨34, true, (238939/500000)⟩⟩, ⟨.polynomial 116, [14, 10, 3], ⟨39, true, (195513/500000)⟩⟩, ⟨.polynomial 90, [120, 11, 3], ⟨49, true, (20129/50000)⟩⟩, ⟨.polynomial 91, [120, 15, 64], ⟨58, true, (50227/100000)⟩⟩, ⟨.polynomial 92, [69, 114, 53], ⟨234, false, (148791/250000)⟩⟩, ⟨.polynomial 43, [115, 16, 32], ⟨245, true, (170977/500000)⟩⟩]
def state80 : List Endpoint := [⟨245, true, (170977/500000)⟩, ⟨234, false, (148791/250000)⟩, ⟨58, true, (50227/100000)⟩, ⟨49, true, (20129/50000)⟩, ⟨39, true, (195513/500000)⟩, ⟨34, true, (238939/500000)⟩, ⟨24, true, (94097/200000)⟩, ⟨479, true, (203973/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨245, true, (170977/500000)⟩, ⟨234, false, (148791/250000)⟩, ⟨58, true, (50227/100000)⟩, ⟨49, true, (20129/50000)⟩, ⟨39, true, (195513/500000)⟩, ⟨34, true, (238939/500000)⟩, ⟨24, true, (94097/200000)⟩, ⟨479, true, (203973/1000000)⟩, ⟨379, true, (24017/200000)⟩, ⟨689, true, (160717/1000000)⟩, ⟨168, true, (27433/100000)⟩, ⟨68, true, (34833/125000)⟩, ⟨26, true, (56897/200000)⟩, ⟨356, true, (12439/100000)⟩, ⟨289, true, (19383/100000)⟩, ⟨79, true, (105607/1000000)⟩, ⟨789, true, (25873/200000)⟩, ⟨256, true, (153271/1000000)⟩, ⟨78, true, (81313/500000)⟩, ⟨27, true, (144639/1000000)⟩, ⟨147, true, (25889/200000)⟩, ⟨149, true, (80741/500000)⟩, ⟨127, true, (46839/500000)⟩, ⟨589, true, (97061/500000)⟩, ⟨359, true, (257493/1000000)⟩, ⟨259, true, (1671/8000)⟩, ⟨145, true, (138997/1000000)⟩, ⟨346, true, (93153/1000000)⟩, ⟨469, true, (58877/500000)⟩, ⟨146, true, (27211/200000)⟩, ⟨456, true, (95683/1000000)⟩, ⟨389, true, (102223/1000000)⟩, ⟨235, true, (61659/500000)⟩, ⟨138, true, (126661/1000000)⟩, ⟨234, true, (125729/1000000)⟩, ⟨458, true, (140781/500000)⟩, ⟨247, true, (49213/125000)⟩, ⟨45, true, (368833/1000000)⟩, ⟨369, true, (108041/500000)⟩, ⟨368, false, (281813/1000000)⟩, ⟨367, true, (12641/62500)⟩, ⟨346, false, (215391/1000000)⟩, ⟨269, true, (65517/250000)⟩, ⟨267, true, (25963/125000)⟩, ⟨579, true, (123089/1000000)⟩, ⟨157, true, (6993/62500)⟩, ⟨478, false, (293941/500000)⟩, ⟨347, false, (313281/500000)⟩, ⟨179, true, (122021/1000000)⟩, ⟨136, false, (596351/1000000)⟩, ⟨68, false, (265851/500000)⟩, ⟨56, false, (583223/1000000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 46, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 69, 70, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 104, [79, 42, 28], ⟨249, true, (236411/500000)⟩⟩, ⟨.polynomial 45, [23, 44, 69], ⟨126, true, (197191/500000)⟩⟩, ⟨.polynomial 124, [24, 80, 50], ⟨129, true, (308699/1000000)⟩⟩, ⟨.polynomial 46, [30, 16, 33], ⟨345, true, (156613/500000)⟩⟩, ⟨.polynomial 93, [64, 57, 39], ⟨358, false, (432793/1000000)⟩⟩, ⟨.polynomial 47, [32, 45, 77], ⟨347, true, (388409/1000000)⟩⟩, ⟨.polynomial 95, [33, 44, 34], ⟨349, true, (426989/1000000)⟩⟩, ⟨.polynomial 105, [56, 46, 17], ⟨138, false, (301917/500000)⟩⟩]
def state81 : List Endpoint := [⟨138, false, (301917/500000)⟩, ⟨349, true, (426989/1000000)⟩, ⟨347, true, (388409/1000000)⟩, ⟨358, false, (432793/1000000)⟩, ⟨345, true, (156613/500000)⟩, ⟨129, true, (308699/1000000)⟩, ⟨126, true, (197191/500000)⟩, ⟨249, true, (236411/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 117, [38, 66, 77], ⟨468, false, (98957/500000)⟩⟩, ⟨.polynomial 106, [21, 59], ⟨28, true, (8539/62500)⟩⟩, ⟨.polynomial 52, [21, 66], ⟨268, true, (70687/500000)⟩⟩, ⟨.polynomial 96, [96, 62], ⟨15, true, (119939/1000000)⟩⟩, ⟨.polynomial 55, [12, 70], ⟨258, true, (212727/1000000)⟩⟩, ⟨.polynomial 97, [49, 59], ⟨278, true, (5233/31250)⟩⟩, ⟨.polynomial 57, [50, 76], ⟨257, true, (70543/500000)⟩⟩, ⟨.polynomial 59, [49], ⟨123, true, (125729/1000000)⟩⟩]
def state82 : List Endpoint := [⟨123, true, (125729/1000000)⟩, ⟨257, true, (70543/500000)⟩, ⟨278, true, (5233/31250)⟩, ⟨258, true, (212727/1000000)⟩, ⟨15, true, (119939/1000000)⟩, ⟨268, true, (70687/500000)⟩, ⟨28, true, (8539/62500)⟩, ⟨468, false, (98957/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 98, [4], ⟨13, true, (119939/1000000)⟩⟩, ⟨.polynomial 60, [43], ⟨134, false, (861003/1000000)⟩⟩, ⟨.polynomial 61, [14], ⟨135, false, (343387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [86, 98, 107, 31, 85, 83], ⟨56, false, (145787/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,8, true⟩, [87, 99, 108, 32, 10, 83], ⟨68, false, (106319/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [88, 100, 109, 33, 75, 22], ⟨236, false, (46829/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [89, 101, 110, 34, 5, 6, 4], ⟨136, false, (119159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [90, 102, 111, 35, 60, 23], ⟨456, true, (95801/1000000)⟩⟩]
def state83 : List Endpoint := [⟨456, true, (95801/1000000)⟩, ⟨136, false, (119159/200000)⟩, ⟨236, false, (46829/100000)⟩, ⟨68, false, (106319/200000)⟩, ⟨56, false, (145787/250000)⟩, ⟨135, false, (343387/500000)⟩, ⟨134, false, (861003/1000000)⟩, ⟨13, true, (119939/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [91, 103, 112, 36, 27, 23], ⟨469, true, (29497/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [91, 10, 111, 44, 108, 22, 95], ⟨179, true, (15259/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [91, 104, 41, 45, 116, 58, 50], ⟨357, true, (223453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [92, 105, 42, 46, 64, 27, 100], ⟨457, true, (36649/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [93, 106, 43, 47, 30, 15, 51], ⟨578, true, (61831/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [94, 107, 44, 48, 40, 18, 38], ⟨678, true, (168417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 59, 28, 109, 111, 106, 63], ⟨368, true, (96571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [92, 51, 53, 67, 112, 107, 64], ⟨378, true, (108119/1000000)⟩⟩]
def state84 : List Endpoint := [⟨378, true, (108119/1000000)⟩, ⟨368, true, (96571/1000000)⟩, ⟨678, true, (168417/1000000)⟩, ⟨578, true, (61831/250000)⟩, ⟨457, true, (36649/200000)⟩, ⟨357, true, (223453/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨469, true, (29497/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [14, 52, 106, 26, 16, 112], ⟨127, true, (93863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 53, 107, 27, 93, 88], ⟨457, false, (85801/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [81, 106, 74, 61, 109, 60, 79], ⟨156, true, (45847/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [82, 107, 75, 62, 59, 108, 79], ⟨569, true, (3809/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 104, 76, 110, 18, 77], ⟨347, false, (62583/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 105, 77, 111, 114, 66], ⟨147, true, (64783/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [15, 106, 78, 112, 91, 95, 29], ⟨478, false, (23507/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 107, 79, 113, 114, 4], ⟨157, true, (1401/12500)⟩⟩]
def state85 : List Endpoint := [⟨157, true, (1401/12500)⟩, ⟨478, false, (23507/40000)⟩, ⟨147, true, (64783/500000)⟩, ⟨347, false, (62583/100000)⟩, ⟨569, true, (3809/31250)⟩, ⟨156, true, (45847/250000)⟩, ⟨457, false, (85801/250000)⟩, ⟨127, true, (93863/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨157, true, (1401/12500)⟩, ⟨478, false, (23507/40000)⟩, ⟨147, true, (64783/500000)⟩, ⟨347, false, (62583/100000)⟩, ⟨569, true, (3809/31250)⟩, ⟨156, true, (45847/250000)⟩, ⟨457, false, (85801/250000)⟩, ⟨127, true, (93863/1000000)⟩, ⟨378, true, (108119/1000000)⟩, ⟨368, true, (96571/1000000)⟩, ⟨678, true, (168417/1000000)⟩, ⟨578, true, (61831/250000)⟩, ⟨457, true, (36649/200000)⟩, ⟨357, true, (223453/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨469, true, (29497/250000)⟩, ⟨456, true, (95801/1000000)⟩, ⟨136, false, (119159/200000)⟩, ⟨236, false, (46829/100000)⟩, ⟨68, false, (106319/200000)⟩, ⟨56, false, (145787/250000)⟩, ⟨135, false, (343387/500000)⟩, ⟨134, false, (861003/1000000)⟩, ⟨123, true, (125729/1000000)⟩, ⟨257, true, (70543/500000)⟩, ⟨278, true, (5233/31250)⟩, ⟨258, true, (212727/1000000)⟩, ⟨15, true, (119939/1000000)⟩, ⟨268, true, (70687/500000)⟩, ⟨28, true, (8539/62500)⟩, ⟨138, false, (301917/500000)⟩, ⟨349, true, (426989/1000000)⟩, ⟨347, true, (388409/1000000)⟩, ⟨358, false, (432793/1000000)⟩, ⟨249, true, (236411/500000)⟩, ⟨234, false, (148791/250000)⟩, ⟨49, true, (20129/50000)⟩, ⟨39, true, (195513/500000)⟩, ⟨34, true, (238939/500000)⟩, ⟨24, true, (94097/200000)⟩, ⟨479, true, (203973/1000000)⟩, ⟨379, true, (24017/200000)⟩, ⟨168, true, (27433/100000)⟩, ⟨356, true, (12439/100000)⟩, ⟨289, true, (19383/100000)⟩, ⟨79, true, (105607/1000000)⟩, ⟨789, true, (25873/200000)⟩, ⟨256, true, (153271/1000000)⟩, ⟨78, true, (81313/500000)⟩, ⟨149, true, (80741/500000)⟩, ⟨359, true, (257493/1000000)⟩, ⟨259, true, (1671/8000)⟩, ⟨346, true, (93153/1000000)⟩, ⟨146, true, (27211/200000)⟩, ⟨389, true, (102223/1000000)⟩, ⟨234, true, (125729/1000000)⟩, ⟨247, true, (49213/125000)⟩, ⟨367, true, (12641/62500)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 39, 41, 43, 44, 45, 46, 47, 48, 50, 53, 54, 55, 56, 57, 58, 61, 64, 65, 67, 69, 71, 74, 76, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 74, 57, 80, 50, 76, 4], ⟨579, true, (24637/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [65, 76, 78, 17, 39, 97, 96], ⟨36, true, (145883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [66, 77, 79, 18, 58, 26, 27], ⟨267, true, (20839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [67, 78, 80, 19, 37, 54, 47], ⟨269, true, (264563/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [68, 79, 81, 20, 70, 86], ⟨346, false, (43009/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [69, 80, 82, 21, 37, 18, 13], ⟨367, true, (20329/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [70, 81, 83, 22, 65, 39], ⟨368, false, (281331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [71, 82, 84, 23, 38, 57, 61], ⟨369, true, (2177/10000)⟩⟩]
def state86 : List Endpoint := [⟨369, true, (2177/10000)⟩, ⟨368, false, (281331/1000000)⟩, ⟨367, true, (20329/100000)⟩, ⟨346, false, (43009/200000)⟩, ⟨269, true, (264563/1000000)⟩, ⟨267, true, (20839/100000)⟩, ⟨36, true, (145883/500000)⟩, ⟨579, true, (24637/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [72, 83, 85, 24, 48, 7, 54], ⟨679, true, (2883/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [72, 51, 86, 62, 64, 32, 96], ⟨236, true, (54483/500000)⟩⟩, ⟨.polynomial 65, [8, 104, 62], ⟨34, true, (477919/1000000)⟩⟩, ⟨.polynomial 66, [104, 103, 23], ⟨45, true, (73849/200000)⟩⟩, ⟨.polynomial 67, [105, 102, 14], ⟨14, true, (157783/500000)⟩⟩, ⟨.polynomial 99, [105, 61, 24], ⟨58, true, (10059/20000)⟩⟩, ⟨.polynomial 118, [102, 59, 5], ⟨69, true, (342757/1000000)⟩⟩, ⟨.polynomial 108, [100, 62, 31], ⟨245, true, (42759/125000)⟩⟩]
def state87 : List Endpoint := [⟨245, true, (42759/125000)⟩, ⟨69, true, (342757/1000000)⟩, ⟨58, true, (10059/20000)⟩, ⟨14, true, (157783/500000)⟩, ⟨45, true, (73849/200000)⟩, ⟨34, true, (477919/1000000)⟩, ⟨236, true, (54483/500000)⟩, ⟨679, true, (2883/20000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 68, [101, 13, 94], ⟨247, true, (39439/100000)⟩⟩, ⟨.polynomial 100, [102, 13, 32], ⟨249, true, (475551/1000000)⟩⟩, ⟨.polynomial 121, [42, 25, 18], ⟨125, true, (347029/1000000)⟩⟩, ⟨.polynomial 110, [71, 62, 35], ⟨345, true, (4896/15625)⟩⟩, ⟨.polynomial 70, [72, 14, 98], ⟨347, true, (389443/1000000)⟩⟩, ⟨.polynomial 72, [101, 62, 35], ⟨139, true, (335157/1000000)⟩⟩, ⟨.polynomial 2, [38, 99, 97], ⟨458, true, (281801/1000000)⟩⟩, ⟨.polynomial 74, [101, 100, 33], ⟨478, true, (354417/1000000)⟩⟩]
def state88 : List Endpoint := [⟨478, true, (354417/1000000)⟩, ⟨458, true, (281801/1000000)⟩, ⟨139, true, (335157/1000000)⟩, ⟨347, true, (389443/1000000)⟩, ⟨345, true, (4896/15625)⟩, ⟨125, true, (347029/1000000)⟩, ⟨249, true, (475551/1000000)⟩, ⟨247, true, (39439/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 5, [47, 106, 111, 107, 54], ⟨234, true, (126251/1000000)⟩⟩, ⟨.polynomial 5, [48, 107, 112, 108, 60], ⟨138, true, (12809/100000)⟩⟩, ⟨.polynomial 75, [49, 69, 16, 107, 43], ⟨235, true, (124031/1000000)⟩⟩, ⟨.polynomial 76, [108, 36, 70, 1, 44], ⟨358, true, (113401/1000000)⟩⟩, ⟨.polynomial 111, [0, 6, 78, 2, 49], ⟨389, true, (51683/500000)⟩⟩, ⟨.polynomial 112, [17, 114, 123, 13, 102], ⟨456, true, (95873/1000000)⟩⟩, ⟨.polynomial 6, [17, 115, 124, 116, 103], ⟨146, true, (136071/1000000)⟩⟩, ⟨.polynomial 101, [125, 13, 67, 116, 104], ⟨469, true, (29589/250000)⟩⟩]
def state89 : List Endpoint := [⟨469, true, (29589/250000)⟩, ⟨146, true, (136071/1000000)⟩, ⟨456, true, (95873/1000000)⟩, ⟨389, true, (51683/500000)⟩, ⟨358, true, (113401/1000000)⟩, ⟨235, true, (124031/1000000)⟩, ⟨138, true, (12809/100000)⟩, ⟨234, true, (126251/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨469, true, (29589/250000)⟩, ⟨146, true, (136071/1000000)⟩, ⟨456, true, (95873/1000000)⟩, ⟨389, true, (51683/500000)⟩, ⟨358, true, (113401/1000000)⟩, ⟨235, true, (124031/1000000)⟩, ⟨138, true, (12809/100000)⟩, ⟨234, true, (126251/1000000)⟩, ⟨478, true, (354417/1000000)⟩, ⟨458, true, (281801/1000000)⟩, ⟨139, true, (335157/1000000)⟩, ⟨347, true, (389443/1000000)⟩, ⟨345, true, (4896/15625)⟩, ⟨125, true, (347029/1000000)⟩, ⟨247, true, (39439/100000)⟩, ⟨245, true, (42759/125000)⟩, ⟨69, true, (342757/1000000)⟩, ⟨58, true, (10059/20000)⟩, ⟨45, true, (73849/200000)⟩, ⟨34, true, (477919/1000000)⟩, ⟨369, true, (2177/10000)⟩, ⟨368, false, (281331/1000000)⟩, ⟨367, true, (20329/100000)⟩, ⟨346, false, (43009/200000)⟩, ⟨269, true, (264563/1000000)⟩, ⟨267, true, (20839/100000)⟩, ⟨36, true, (145883/500000)⟩, ⟨579, true, (24637/200000)⟩, ⟨157, true, (1401/12500)⟩, ⟨478, false, (23507/40000)⟩, ⟨147, true, (64783/500000)⟩, ⟨347, false, (62583/100000)⟩, ⟨156, true, (45847/250000)⟩, ⟨457, false, (85801/250000)⟩, ⟨368, true, (96571/1000000)⟩, ⟨578, true, (61831/250000)⟩, ⟨357, true, (223453/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨136, false, (119159/200000)⟩, ⟨236, false, (46829/100000)⟩, ⟨68, false, (106319/200000)⟩, ⟨56, false, (145787/250000)⟩, ⟨135, false, (343387/500000)⟩, ⟨134, false, (861003/1000000)⟩, ⟨123, true, (125729/1000000)⟩, ⟨257, true, (70543/500000)⟩, ⟨278, true, (5233/31250)⟩, ⟨258, true, (212727/1000000)⟩, ⟨15, true, (119939/1000000)⟩, ⟨268, true, (70687/500000)⟩, ⟨28, true, (8539/62500)⟩, ⟨39, true, (195513/500000)⟩, ⟨24, true, (94097/200000)⟩, ⟨479, true, (203973/1000000)⟩, ⟨289, true, (19383/100000)⟩, ⟨149, true, (80741/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 41, 43, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 69, 71, 72, 76, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 122, [7, 1, 83, 81, 65], ⟨346, true, (23309/250000)⟩⟩, ⟨.polynomial 102, [13, 56, 82, 78, 64], ⟨145, true, (139437/1000000)⟩⟩, ⟨.polynomial 77, [20, 76, 50, 79, 61], ⟨59, true, (148673/1000000)⟩⟩, ⟨.polynomial 10, [18, 77, 16, 80, 62], ⟨259, true, (26179/125000)⟩⟩, ⟨.polynomial 12, [83, 13, 8, 2, 68], ⟨158, true, (357739/1000000)⟩⟩, ⟨.polynomial 13, [17, 79, 84, 82, 64], ⟨359, true, (128861/500000)⟩⟩, ⟨.polynomial 14, [15, 80, 83, 1, 65], ⟨589, true, (19437/100000)⟩⟩, ⟨.polynomial 123, [51, 37, 91, 85, 50], ⟨127, true, (93881/1000000)⟩⟩]
def state90 : List Endpoint := [⟨127, true, (93881/1000000)⟩, ⟨589, true, (19437/100000)⟩, ⟨359, true, (128861/500000)⟩, ⟨158, true, (357739/1000000)⟩, ⟨259, true, (26179/125000)⟩, ⟨59, true, (148673/1000000)⟩, ⟨145, true, (139437/1000000)⟩, ⟨346, true, (23309/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 78, [89, 82, 18, 6, 50], ⟨149, true, (81013/500000)⟩⟩, ⟨.polynomial 79, [90, 81, 87, 10, 47], ⟨147, true, (129569/1000000)⟩⟩, ⟨.polynomial 103, [101, 55, 100, 24, 43], ⟨27, true, (145101/1000000)⟩⟩, ⟨.polynomial 113, [102, 47, 101, 22, 44], ⟨37, true, (519/3125)⟩⟩, ⟨.polynomial 80, [103, 47, 102, 20, 45], ⟨78, true, (163057/1000000)⟩⟩, ⟨.polynomial 114, [86, 65, 62, 31, 60, 105, 80], ⟨256, true, (38427/250000)⟩⟩, ⟨.polynomial 115, [60, 11, 68, 104, 96, 31, 84], ⟨789, true, (25999/200000)⟩⟩, ⟨.polynomial 82, [89, 106, 6, 105, 92, 103, 74], ⟨79, true, (26443/250000)⟩⟩]
def state91 : List Endpoint := [⟨79, true, (26443/250000)⟩, ⟨789, true, (25999/200000)⟩, ⟨256, true, (38427/250000)⟩, ⟨78, true, (163057/1000000)⟩, ⟨37, true, (519/3125)⟩, ⟨27, true, (145101/1000000)⟩, ⟨147, true, (129569/1000000)⟩, ⟨149, true, (81013/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 119, [36, 66, 32, 101, 67, 65, 72], ⟨289, true, (6099/31250)⟩⟩, ⟨.polynomial 120, [98, 90, 23, 19, 97, 49, 78], ⟨356, true, (124673/1000000)⟩⟩, ⟨.polynomial 28, [70, 91, 101, 35, 110, 65, 80], ⟨26, true, (8917/31250)⟩⟩, ⟨.polynomial 32, [38, 92, 37, 53, 113, 94, 83], ⟨68, true, (69733/250000)⟩⟩, ⟨.polynomial 33, [18, 54, 99, 95, 101, 93, 84], ⟨168, true, (274477/1000000)⟩⟩, ⟨.polynomial 88, [95, 96, 12, 94, 98, 0, 80], ⟨689, true, (160927/1000000)⟩⟩, ⟨.polynomial 36, [29, 59, 103, 104, 66, 75, 87], ⟨379, true, (60239/500000)⟩⟩, ⟨.polynomial 89, [35, 60, 21, 0, 104, 50, 65], ⟨479, true, (204637/1000000)⟩⟩]
def state92 : List Endpoint := [⟨479, true, (204637/1000000)⟩, ⟨379, true, (60239/500000)⟩, ⟨689, true, (160927/1000000)⟩, ⟨168, true, (274477/1000000)⟩, ⟨68, true, (69733/250000)⟩, ⟨26, true, (8917/31250)⟩, ⟨356, true, (124673/1000000)⟩, ⟨289, true, (6099/31250)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨479, true, (204637/1000000)⟩, ⟨379, true, (60239/500000)⟩, ⟨689, true, (160927/1000000)⟩, ⟨168, true, (274477/1000000)⟩, ⟨68, true, (69733/250000)⟩, ⟨26, true, (8917/31250)⟩, ⟨356, true, (124673/1000000)⟩, ⟨289, true, (6099/31250)⟩, ⟨79, true, (26443/250000)⟩, ⟨789, true, (25999/200000)⟩, ⟨256, true, (38427/250000)⟩, ⟨78, true, (163057/1000000)⟩, ⟨37, true, (519/3125)⟩, ⟨27, true, (145101/1000000)⟩, ⟨147, true, (129569/1000000)⟩, ⟨149, true, (81013/500000)⟩, ⟨127, true, (93881/1000000)⟩, ⟨589, true, (19437/100000)⟩, ⟨359, true, (128861/500000)⟩, ⟨259, true, (26179/125000)⟩, ⟨145, true, (139437/1000000)⟩, ⟨346, true, (23309/250000)⟩, ⟨469, true, (29589/250000)⟩, ⟨456, true, (95873/1000000)⟩, ⟨389, true, (51683/500000)⟩, ⟨235, true, (124031/1000000)⟩, ⟨138, true, (12809/100000)⟩, ⟨234, true, (126251/1000000)⟩, ⟨458, true, (281801/1000000)⟩, ⟨247, true, (39439/100000)⟩, ⟨45, true, (73849/200000)⟩, ⟨369, true, (2177/10000)⟩, ⟨368, false, (281331/1000000)⟩, ⟨367, true, (20329/100000)⟩, ⟨346, false, (43009/200000)⟩, ⟨269, true, (264563/1000000)⟩, ⟨267, true, (20839/100000)⟩, ⟨36, true, (145883/500000)⟩, ⟨579, true, (24637/200000)⟩, ⟨157, true, (1401/12500)⟩, ⟨478, false, (23507/40000)⟩, ⟨347, false, (62583/100000)⟩, ⟨578, true, (61831/250000)⟩, ⟨179, true, (15259/125000)⟩, ⟨136, false, (119159/200000)⟩, ⟨236, false, (46829/100000)⟩, ⟨68, false, (106319/200000)⟩, ⟨56, false, (145787/250000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 29, 30, 31, 33, 38, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 59, 61, 62, 63, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 37, [5, 84, 75], ⟨24, true, (29459/62500)⟩⟩, ⟨.polynomial 39, [38, 85, 22], ⟨34, true, (239001/500000)⟩⟩, ⟨.polynomial 116, [14, 10, 3], ⟨39, true, (39233/100000)⟩⟩, ⟨.polynomial 41, [86, 83, 17], ⟨14, true, (315569/1000000)⟩⟩, ⟨.polynomial 90, [87, 12, 4], ⟨49, true, (403409/1000000)⟩⟩, ⟨.polynomial 91, [87, 16, 47], ⟨58, true, (503381/1000000)⟩⟩, ⟨.polynomial 92, [51, 81, 40], ⟨234, false, (118067/200000)⟩⟩, ⟨.polynomial 43, [82, 17, 30], ⟨245, true, (342581/1000000)⟩⟩]
def state93 : List Endpoint := [⟨245, true, (342581/1000000)⟩, ⟨234, false, (118067/200000)⟩, ⟨58, true, (503381/1000000)⟩, ⟨49, true, (403409/1000000)⟩, ⟨14, true, (315569/1000000)⟩, ⟨39, true, (39233/100000)⟩, ⟨34, true, (239001/500000)⟩, ⟨24, true, (29459/62500)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 104, [83, 43, 30], ⟨249, true, (475919/1000000)⟩⟩, ⟨.polynomial 45, [25, 45, 73], ⟨126, true, (395271/1000000)⟩⟩, ⟨.polynomial 124, [26, 84, 53], ⟨129, true, (308953/1000000)⟩⟩, ⟨.polynomial 46, [32, 17, 34], ⟨345, true, (156891/500000)⟩⟩, ⟨.polynomial 93, [68, 61, 40], ⟨358, false, (216277/500000)⟩⟩, ⟨.polynomial 47, [34, 46, 81], ⟨347, true, (194763/500000)⟩⟩, ⟨.polynomial 95, [35, 45, 36], ⟨349, true, (107323/250000)⟩⟩, ⟨.polynomial 105, [59, 47, 18], ⟨138, false, (602649/1000000)⟩⟩]
def state94 : List Endpoint := [⟨138, false, (602649/1000000)⟩, ⟨349, true, (107323/250000)⟩, ⟨347, true, (194763/500000)⟩, ⟨358, false, (216277/500000)⟩, ⟨345, true, (156891/500000)⟩, ⟨129, true, (308953/1000000)⟩, ⟨126, true, (395271/1000000)⟩, ⟨249, true, (475919/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 117, [39, 70, 81], ⟨468, false, (49431/250000)⟩⟩, ⟨.polynomial 106, [22, 63], ⟨28, true, (68533/500000)⟩⟩, ⟨.polynomial 52, [22, 70], ⟨268, true, (14151/100000)⟩⟩, ⟨.polynomial 96, [100, 66], ⟨15, true, (119959/1000000)⟩⟩, ⟨.polynomial 55, [12, 74], ⟨258, true, (213117/1000000)⟩⟩, ⟨.polynomial 97, [50, 61], ⟨278, true, (167827/1000000)⟩⟩, ⟨.polynomial 57, [51, 80], ⟨257, true, (35333/250000)⟩⟩, ⟨.polynomial 59, [50], ⟨123, true, (126251/1000000)⟩⟩]
def state95 : List Endpoint := [⟨123, true, (126251/1000000)⟩, ⟨257, true, (35333/250000)⟩, ⟨278, true, (167827/1000000)⟩, ⟨258, true, (213117/1000000)⟩, ⟨15, true, (119959/1000000)⟩, ⟨268, true, (14151/100000)⟩, ⟨28, true, (68533/500000)⟩, ⟨468, false, (49431/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 98, [4], ⟨13, true, (119959/1000000)⟩⟩, ⟨.polynomial 60, [45], ⟨134, false, (860563/1000000)⟩⟩, ⟨.polynomial 61, [14], ⟨135, false, (343109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [90, 102, 111, 32, 89, 87], ⟨56, false, (291553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [91, 103, 112, 33, 78, 21], ⟨236, false, (464763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [92, 104, 113, 34, 4, 5, 3], ⟨136, false, (595401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [93, 105, 114, 35, 60, 22], ⟨456, true, (95941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [94, 106, 115, 36, 27, 107], ⟨146, true, (17009/125000)⟩⟩]
def state96 : List Endpoint := [⟨146, true, (17009/125000)⟩, ⟨456, true, (95941/1000000)⟩, ⟨136, false, (595401/1000000)⟩, ⟨236, false, (464763/1000000)⟩, ⟨56, false, (291553/500000)⟩, ⟨135, false, (343109/500000)⟩, ⟨134, false, (860563/1000000)⟩, ⟨13, true, (119959/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [95, 107, 116, 37, 27, 23], ⟨469, true, (59259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [95, 10, 115, 46, 112, 22, 99], ⟨179, true, (61053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [95, 108, 42, 47, 120, 59, 52], ⟨357, true, (56009/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [96, 109, 43, 48, 65, 27, 104], ⟨457, true, (91749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [97, 110, 44, 49, 30, 15, 53], ⟨578, true, (247743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [98, 111, 45, 50, 41, 18, 39], ⟨678, true, (5269/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [95, 6, 28, 113, 115, 110, 64], ⟨368, true, (96723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [96, 53, 55, 68, 116, 111, 65], ⟨378, true, (108789/1000000)⟩⟩]
def state97 : List Endpoint := [⟨378, true, (108789/1000000)⟩, ⟨368, true, (96723/1000000)⟩, ⟨678, true, (5269/31250)⟩, ⟨578, true, (247743/1000000)⟩, ⟨457, true, (91749/500000)⟩, ⟨357, true, (56009/250000)⟩, ⟨179, true, (61053/500000)⟩, ⟨469, true, (59259/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨378, true, (108789/1000000)⟩, ⟨368, true, (96723/1000000)⟩, ⟨678, true, (5269/31250)⟩, ⟨578, true, (247743/1000000)⟩, ⟨457, true, (91749/500000)⟩, ⟨357, true, (56009/250000)⟩, ⟨179, true, (61053/500000)⟩, ⟨469, true, (59259/500000)⟩, ⟨146, true, (17009/125000)⟩, ⟨456, true, (95941/1000000)⟩, ⟨136, false, (595401/1000000)⟩, ⟨236, false, (464763/1000000)⟩, ⟨56, false, (291553/500000)⟩, ⟨135, false, (343109/500000)⟩, ⟨134, false, (860563/1000000)⟩, ⟨123, true, (126251/1000000)⟩, ⟨257, true, (35333/250000)⟩, ⟨278, true, (167827/1000000)⟩, ⟨258, true, (213117/1000000)⟩, ⟨268, true, (14151/100000)⟩, ⟨28, true, (68533/500000)⟩, ⟨468, false, (49431/250000)⟩, ⟨138, false, (602649/1000000)⟩, ⟨349, true, (107323/250000)⟩, ⟨347, true, (194763/500000)⟩, ⟨358, false, (216277/500000)⟩, ⟨249, true, (475919/1000000)⟩, ⟨234, false, (118067/200000)⟩, ⟨49, true, (403409/1000000)⟩, ⟨39, true, (39233/100000)⟩, ⟨34, true, (239001/500000)⟩, ⟨24, true, (29459/62500)⟩, ⟨479, true, (204637/1000000)⟩, ⟨379, true, (60239/500000)⟩, ⟨356, true, (124673/1000000)⟩, ⟨289, true, (6099/31250)⟩, ⟨79, true, (26443/250000)⟩, ⟨789, true, (25999/200000)⟩, ⟨256, true, (38427/250000)⟩, ⟨78, true, (163057/1000000)⟩, ⟨147, true, (129569/1000000)⟩, ⟨149, true, (81013/500000)⟩, ⟨359, true, (128861/500000)⟩, ⟨259, true, (26179/125000)⟩, ⟨145, true, (139437/1000000)⟩, ⟨346, true, (23309/250000)⟩, ⟨389, true, (51683/500000)⟩, ⟨247, true, (39439/100000)⟩, ⟨367, true, (20329/100000)⟩, ⟨346, false, (43009/200000)⟩, ⟨579, true, (24637/200000)⟩, ⟨157, true, (1401/12500)⟩, ⟨347, false, (62583/100000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 31, 33, 35, 37, 38, 39, 40, 41, 46, 47, 48, 49, 50, 51, 54, 55, 58, 59, 60, 61, 64, 69, 73, 74, 78, 79, 81, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [14, 40, 74, 24, 15, 80], ⟨127, true, (11751/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [15, 41, 75, 25, 61, 56], ⟨457, false, (171467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [54, 74, 50, 47, 77, 46, 53], ⟨156, true, (2297/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [55, 75, 51, 48, 45, 76, 53], ⟨569, true, (4879/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [14, 72, 52, 78, 18, 53], ⟨347, false, (312659/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 73, 53, 79, 82, 13], ⟨147, true, (64827/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,8, false⟩, [16, 74, 54, 80, 60, 63, 27], ⟨478, false, (36721/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 75, 55, 81, 82, 4], ⟨157, true, (28053/250000)⟩⟩]
def state98 : List Endpoint := [⟨157, true, (28053/250000)⟩, ⟨478, false, (36721/62500)⟩, ⟨147, true, (64827/500000)⟩, ⟨347, false, (312659/500000)⟩, ⟨569, true, (4879/40000)⟩, ⟨156, true, (2297/12500)⟩, ⟨457, false, (171467/500000)⟩, ⟨127, true, (11751/125000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 76, 56, 82, 50, 78, 4], ⟨579, true, (61627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [67, 78, 80, 18, 39, 99, 98], ⟨36, true, (72949/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [68, 79, 81, 19, 57, 26, 27], ⟨267, true, (208783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [69, 80, 82, 20, 37, 54, 46], ⟨269, true, (266137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [70, 81, 83, 21, 72, 88], ⟨346, false, (214843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [71, 82, 84, 22, 37, 18, 13], ⟨367, true, (204047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,8, true⟩, [72, 83, 85, 23, 68, 39], ⟨368, false, (70263/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [73, 84, 86, 24, 38, 57, 61], ⟨369, true, (218903/1000000)⟩⟩]
def state99 : List Endpoint := [⟨369, true, (218903/1000000)⟩, ⟨368, false, (70263/250000)⟩, ⟨367, true, (204047/1000000)⟩, ⟨346, false, (214843/1000000)⟩, ⟨269, true, (266137/1000000)⟩, ⟨267, true, (208783/1000000)⟩, ⟨36, true, (72949/250000)⟩, ⟨579, true, (61627/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [74, 85, 87, 25, 48, 7, 53], ⟨679, true, (18063/125000)⟩⟩, ⟨.polynomial 65, [7, 105, 62], ⟨34, true, (29877/62500)⟩⟩, ⟨.polynomial 66, [105, 104, 22], ⟨45, true, (184749/500000)⟩⟩, ⟨.polynomial 67, [106, 103, 13], ⟨14, true, (157827/500000)⟩⟩, ⟨.polynomial 99, [106, 59, 23], ⟨58, true, (2519/5000)⟩⟩, ⟨.polynomial 118, [103, 57, 4], ⟨69, true, (85819/250000)⟩⟩, ⟨.polynomial 108, [101, 60, 31], ⟨245, true, (342649/1000000)⟩⟩, ⟨.polynomial 68, [102, 12, 95], ⟨247, true, (394783/1000000)⟩⟩]
def state100 : List Endpoint := [⟨247, true, (394783/1000000)⟩, ⟨245, true, (342649/1000000)⟩, ⟨69, true, (85819/250000)⟩, ⟨58, true, (2519/5000)⟩, ⟨14, true, (157827/500000)⟩, ⟨45, true, (184749/500000)⟩, ⟨34, true, (29877/62500)⟩, ⟨679, true, (18063/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 100, [103, 12, 31], ⟨249, true, (95531/200000)⟩⟩, ⟨.polynomial 121, [41, 24, 17], ⟨125, true, (10861/31250)⟩⟩, ⟨.polynomial 110, [71, 60, 35], ⟨345, true, (6277/20000)⟩⟩, ⟨.polynomial 72, [101, 60, 33], ⟨139, true, (10487/31250)⟩⟩, ⟨.polynomial 2, [37, 99, 97], ⟨458, true, (281941/1000000)⟩⟩, ⟨.polynomial 74, [101, 100, 31], ⟨478, true, (22163/62500)⟩⟩, ⟨.polynomial 5, [45, 106, 111, 107, 52], ⟨234, true, (6329/50000)⟩⟩, ⟨.polynomial 5, [46, 107, 112, 108, 58], ⟨138, true, (6461/50000)⟩⟩]
def state101 : List Endpoint := [⟨138, true, (6461/50000)⟩, ⟨234, true, (6329/50000)⟩, ⟨478, true, (22163/62500)⟩, ⟨458, true, (281941/1000000)⟩, ⟨139, true, (10487/31250)⟩, ⟨345, true, (6277/20000)⟩, ⟨125, true, (10861/31250)⟩, ⟨249, true, (95531/200000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨138, true, (6461/50000)⟩, ⟨234, true, (6329/50000)⟩, ⟨478, true, (22163/62500)⟩, ⟨458, true, (281941/1000000)⟩, ⟨139, true, (10487/31250)⟩, ⟨345, true, (6277/20000)⟩, ⟨125, true, (10861/31250)⟩, ⟨249, true, (95531/200000)⟩, ⟨247, true, (394783/1000000)⟩, ⟨245, true, (342649/1000000)⟩, ⟨69, true, (85819/250000)⟩, ⟨58, true, (2519/5000)⟩, ⟨14, true, (157827/500000)⟩, ⟨45, true, (184749/500000)⟩, ⟨34, true, (29877/62500)⟩, ⟨369, true, (218903/1000000)⟩, ⟨368, false, (70263/250000)⟩, ⟨367, true, (204047/1000000)⟩, ⟨346, false, (214843/1000000)⟩, ⟨269, true, (266137/1000000)⟩, ⟨267, true, (208783/1000000)⟩, ⟨36, true, (72949/250000)⟩, ⟨579, true, (61627/500000)⟩, ⟨157, true, (28053/250000)⟩, ⟨478, false, (36721/62500)⟩, ⟨147, true, (64827/500000)⟩, ⟨347, false, (312659/500000)⟩, ⟨156, true, (2297/12500)⟩, ⟨457, false, (171467/500000)⟩, ⟨368, true, (96723/1000000)⟩, ⟨578, true, (247743/1000000)⟩, ⟨179, true, (61053/500000)⟩, ⟨136, false, (595401/1000000)⟩, ⟨236, false, (464763/1000000)⟩, ⟨56, false, (291553/500000)⟩, ⟨135, false, (343109/500000)⟩, ⟨134, false, (860563/1000000)⟩, ⟨123, true, (126251/1000000)⟩, ⟨257, true, (35333/250000)⟩, ⟨258, true, (213117/1000000)⟩, ⟨268, true, (14151/100000)⟩, ⟨28, true, (68533/500000)⟩, ⟨49, true, (403409/1000000)⟩, ⟨39, true, (39233/100000)⟩, ⟨24, true, (29459/62500)⟩, ⟨479, true, (204637/1000000)⟩, ⟨356, true, (124673/1000000)⟩, ⟨149, true, (81013/500000)⟩, ⟨36, false, (598971/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 35, 38, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 60, 61, 63, 64, 66, 73, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 76, [69, 29, 46, 0, 32], ⟨358, true, (113911/1000000)⟩⟩, ⟨.polynomial 112, [14, 74, 82, 10, 62], ⟨456, true, (19197/200000)⟩⟩, ⟨.polynomial 6, [14, 75, 83, 76, 63], ⟨146, true, (136083/1000000)⟩⟩, ⟨.polynomial 101, [84, 10, 45, 76, 64], ⟨469, true, (3711/31250)⟩⟩, ⟨.polynomial 122, [5, 1, 77, 75, 59], ⟨346, true, (93289/1000000)⟩⟩, ⟨.polynomial 102, [10, 52, 76, 72, 58], ⟨145, true, (69871/500000)⟩⟩, ⟨.polynomial 10, [15, 70, 12, 73, 55], ⟨259, true, (104883/500000)⟩⟩, ⟨.polynomial 12, [76, 10, 6, 1, 61], ⟨158, true, (358127/1000000)⟩⟩]
def state102 : List Endpoint := [⟨158, true, (358127/1000000)⟩, ⟨259, true, (104883/500000)⟩, ⟨145, true, (69871/500000)⟩, ⟨346, true, (93289/1000000)⟩, ⟨469, true, (3711/31250)⟩, ⟨146, true, (136083/1000000)⟩, ⟨456, true, (19197/200000)⟩, ⟨358, true, (113911/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 14, [11, 72, 75, 0, 57], ⟨589, true, (19453/100000)⟩⟩, ⟨.polynomial 123, [46, 34, 83, 77, 45], ⟨127, true, (4701/50000)⟩⟩, ⟨.polynomial 78, [81, 74, 14, 4, 45], ⟨149, true, (162393/1000000)⟩⟩, ⟨.polynomial 79, [82, 73, 79, 8, 43], ⟨147, true, (16207/125000)⟩⟩, ⟨.polynomial 103, [92, 50, 91, 20, 40], ⟨27, true, (36347/250000)⟩⟩, ⟨.polynomial 80, [93, 43, 92, 15, 41], ⟨78, true, (163351/1000000)⟩⟩, ⟨.polynomial 114, [77, 58, 54, 27, 53, 95, 71], ⟨256, true, (19247/125000)⟩⟩, ⟨.polynomial 82, [79, 95, 4, 94, 82, 92, 64], ⟨79, true, (26471/250000)⟩⟩]
def state103 : List Endpoint := [⟨79, true, (26471/250000)⟩, ⟨256, true, (19247/125000)⟩, ⟨78, true, (163351/1000000)⟩, ⟨27, true, (36347/250000)⟩, ⟨147, true, (16207/125000)⟩, ⟨149, true, (162393/1000000)⟩, ⟨127, true, (4701/50000)⟩, ⟨589, true, (19453/100000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 119, [31, 57, 26, 91, 59, 56, 64], ⟨289, true, (98041/500000)⟩⟩, ⟨.polynomial 120, [88, 80, 17, 15, 87, 44, 68], ⟨356, true, (62441/500000)⟩⟩, ⟨.polynomial 28, [62, 81, 91, 29, 99, 57, 70], ⟨26, true, (285849/1000000)⟩⟩, ⟨.polynomial 32, [33, 82, 32, 48, 102, 84, 73], ⟨68, true, (34891/125000)⟩⟩, ⟨.polynomial 33, [14, 49, 89, 85, 91, 83, 74], ⟨168, true, (137293/500000)⟩⟩, ⟨.polynomial 88, [85, 86, 10, 84, 88, 0, 70], ⟨689, true, (10067/62500)⟩⟩, ⟨.polynomial 36, [23, 53, 93, 94, 59, 67, 77], ⟨379, true, (60373/500000)⟩⟩, ⟨.polynomial 89, [28, 54, 17, 0, 94, 45, 58], ⟨479, true, (205087/1000000)⟩⟩]
def state104 : List Endpoint := [⟨479, true, (205087/1000000)⟩, ⟨379, true, (60373/500000)⟩, ⟨689, true, (10067/62500)⟩, ⟨168, true, (137293/500000)⟩, ⟨68, true, (34891/125000)⟩, ⟨26, true, (285849/1000000)⟩, ⟨356, true, (62441/500000)⟩, ⟨289, true, (98041/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨479, true, (205087/1000000)⟩, ⟨379, true, (60373/500000)⟩, ⟨689, true, (10067/62500)⟩, ⟨168, true, (137293/500000)⟩, ⟨68, true, (34891/125000)⟩, ⟨26, true, (285849/1000000)⟩, ⟨356, true, (62441/500000)⟩, ⟨289, true, (98041/500000)⟩, ⟨79, true, (26471/250000)⟩, ⟨256, true, (19247/125000)⟩, ⟨78, true, (163351/1000000)⟩, ⟨27, true, (36347/250000)⟩, ⟨147, true, (16207/125000)⟩, ⟨149, true, (162393/1000000)⟩, ⟨127, true, (4701/50000)⟩, ⟨589, true, (19453/100000)⟩, ⟨259, true, (104883/500000)⟩, ⟨145, true, (69871/500000)⟩, ⟨346, true, (93289/1000000)⟩, ⟨469, true, (3711/31250)⟩, ⟨456, true, (19197/200000)⟩, ⟨138, true, (6461/50000)⟩, ⟨234, true, (6329/50000)⟩, ⟨247, true, (394783/1000000)⟩, ⟨45, true, (184749/500000)⟩, ⟨368, false, (70263/250000)⟩, ⟨367, true, (204047/1000000)⟩, ⟨346, false, (214843/1000000)⟩, ⟨269, true, (266137/1000000)⟩, ⟨267, true, (208783/1000000)⟩, ⟨36, true, (72949/250000)⟩, ⟨157, true, (28053/250000)⟩, ⟨478, false, (36721/62500)⟩, ⟨347, false, (312659/500000)⟩, ⟨578, true, (247743/1000000)⟩, ⟨179, true, (61053/500000)⟩, ⟨136, false, (595401/1000000)⟩, ⟨236, false, (464763/1000000)⟩, ⟨56, false, (291553/500000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 32, 37, 40, 41, 42, 43, 44, 45, 47, 48, 50, 54, 55, 56, 57, 58, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 37, [5, 70, 62], ⟨24, true, (471849/1000000)⟩⟩, ⟨.polynomial 39, [31, 71, 19], ⟨34, true, (95617/200000)⟩⟩, ⟨.polynomial 41, [71, 68, 14], ⟨14, true, (39457/125000)⟩⟩, ⟨.polynomial 90, [72, 11, 3], ⟨49, true, (403971/1000000)⟩⟩, ⟨.polynomial 91, [72, 14, 38], ⟨58, true, (252047/500000)⟩⟩, ⟨.polynomial 92, [42, 67, 32], ⟨234, false, (293303/500000)⟩⟩, ⟨.polynomial 43, [68, 15, 26], ⟨245, true, (342961/1000000)⟩⟩, ⟨.polynomial 104, [69, 35, 26], ⟨249, true, (477889/1000000)⟩⟩]
def state105 : List Endpoint := [⟨249, true, (477889/1000000)⟩, ⟨245, true, (342961/1000000)⟩, ⟨234, false, (293303/500000)⟩, ⟨58, true, (252047/500000)⟩, ⟨49, true, (403971/1000000)⟩, ⟨14, true, (39457/125000)⟩, ⟨34, true, (95617/200000)⟩, ⟨24, true, (471849/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 45, [22, 37, 59], ⟨126, true, (395803/1000000)⟩⟩, ⟨.polynomial 124, [23, 70, 44], ⟨129, true, (154563/500000)⟩⟩, ⟨.polynomial 46, [28, 16, 30], ⟨345, true, (78539/250000)⟩⟩, ⟨.polynomial 47, [29, 37, 66], ⟨347, true, (6099/15625)⟩⟩, ⟨.polynomial 105, [48, 37, 15], ⟨138, false, (601867/1000000)⟩⟩, ⟨.polynomial 52, [17, 53], ⟨268, true, (14161/100000)⟩⟩, ⟨.polynomial 96, [81, 52], ⟨15, true, (119971/1000000)⟩⟩, ⟨.polynomial 55, [8, 57], ⟨258, true, (106677/500000)⟩⟩]
def state106 : List Endpoint := [⟨258, true, (106677/500000)⟩, ⟨15, true, (119971/1000000)⟩, ⟨268, true, (14161/100000)⟩, ⟨138, false, (601867/1000000)⟩, ⟨347, true, (6099/15625)⟩, ⟨345, true, (78539/250000)⟩, ⟨129, true, (154563/500000)⟩, ⟨126, true, (395803/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 97, [39, 48], ⟨278, true, (10503/62500)⟩⟩, ⟨.polynomial 57, [40, 63], ⟨257, true, (4421/31250)⟩⟩, ⟨.polynomial 59, [40], ⟨123, true, (6329/50000)⟩⟩, ⟨.polynomial 98, [4], ⟨13, true, (119971/1000000)⟩⟩, ⟨.polynomial 60, [37], ⟨134, false, (430129/500000)⟩⟩, ⟨.polynomial 61, [10], ⟨135, false, (171461/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 84, 92, 27, 71, 69], ⟨56, false, (291541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [73, 85, 93, 28, 3, 4, 2], ⟨136, false, (148783/250000)⟩⟩]
def state107 : List Endpoint := [⟨136, false, (148783/250000)⟩, ⟨56, false, (291541/500000)⟩, ⟨135, false, (171461/250000)⟩, ⟨134, false, (430129/500000)⟩, ⟨13, true, (119971/1000000)⟩, ⟨123, true, (6329/50000)⟩, ⟨257, true, (4421/31250)⟩, ⟨278, true, (10503/62500)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [74, 86, 94, 29, 48, 17], ⟨456, true, (96027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 87, 95, 30, 22, 88], ⟨146, true, (34021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [76, 88, 96, 31, 22, 18], ⟨469, true, (118859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [76, 9, 95, 38, 92, 17, 80], ⟨179, true, (12213/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 89, 36, 39, 52, 21, 84], ⟨457, true, (91829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [77, 90, 37, 40, 24, 13, 44], ⟨578, true, (24801/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [78, 91, 38, 41, 34, 16, 32], ⟨678, true, (33749/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 5, 22, 93, 95, 90, 52], ⟨368, true, (96843/1000000)⟩⟩]
def state108 : List Endpoint := [⟨368, true, (96843/1000000)⟩, ⟨678, true, (33749/200000)⟩, ⟨578, true, (24801/100000)⟩, ⟨457, true, (91829/500000)⟩, ⟨179, true, (12213/100000)⟩, ⟨469, true, (118859/1000000)⟩, ⟨146, true, (34021/250000)⟩, ⟨456, true, (96027/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨368, true, (96843/1000000)⟩, ⟨678, true, (33749/200000)⟩, ⟨578, true, (24801/100000)⟩, ⟨457, true, (91829/500000)⟩, ⟨179, true, (12213/100000)⟩, ⟨469, true, (118859/1000000)⟩, ⟨146, true, (34021/250000)⟩, ⟨456, true, (96027/1000000)⟩, ⟨136, false, (148783/250000)⟩, ⟨56, false, (291541/500000)⟩, ⟨135, false, (171461/250000)⟩, ⟨134, false, (430129/500000)⟩, ⟨123, true, (6329/50000)⟩, ⟨257, true, (4421/31250)⟩, ⟨278, true, (10503/62500)⟩, ⟨258, true, (106677/500000)⟩, ⟨138, false, (601867/1000000)⟩, ⟨347, true, (6099/15625)⟩, ⟨249, true, (477889/1000000)⟩, ⟨234, false, (293303/500000)⟩, ⟨49, true, (403971/1000000)⟩, ⟨34, true, (95617/200000)⟩, ⟨24, true, (471849/1000000)⟩, ⟨379, true, (60373/500000)⟩, ⟨356, true, (62441/500000)⟩, ⟨289, true, (98041/500000)⟩, ⟨256, true, (19247/125000)⟩, ⟨78, true, (163351/1000000)⟩, ⟨147, true, (16207/125000)⟩, ⟨149, true, (162393/1000000)⟩, ⟨259, true, (104883/500000)⟩, ⟨145, true, (69871/500000)⟩, ⟨346, true, (93289/1000000)⟩, ⟨247, true, (394783/1000000)⟩, ⟨367, true, (204047/1000000)⟩, ⟨157, true, (28053/250000)⟩, ⟨347, false, (312659/500000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨124, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 24, 26, 28, 30, 31, 33, 38, 39, 41, 42, 44, 45, 48, 49, 50, 55, 58, 63, 65, 71, 73, 74, 75, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 28, 50, 17, 41, 37], ⟨457, false, (342741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [37, 49, 35, 33, 52, 32, 36], ⟨156, true, (184021/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 46, 36, 52, 55, 8], ⟨147, true, (25943/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [42, 48, 50, 10, 24, 68, 67], ⟨36, true, (36477/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [43, 49, 51, 11, 37, 17, 18], ⟨267, true, (209009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [44, 50, 52, 12, 23, 35, 30], ⟨269, true, (53433/200000)⟩⟩, ⟨.polynomial 65, [2, 69, 38], ⟨34, true, (95621/200000)⟩⟩, ⟨.polynomial 66, [69, 68, 10], ⟨45, true, (184829/500000)⟩⟩]
def state109 : List Endpoint := [⟨45, true, (184829/500000)⟩, ⟨34, true, (95621/200000)⟩, ⟨269, true, (53433/200000)⟩, ⟨267, true, (209009/1000000)⟩, ⟨36, true, (36477/125000)⟩, ⟨147, true, (25943/200000)⟩, ⟨156, true, (184021/1000000)⟩, ⟨457, false, (342741/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 67, [70, 67, 5], ⟨14, true, (63143/200000)⟩⟩, ⟨.polynomial 99, [70, 36, 11], ⟨58, true, (504361/1000000)⟩⟩, ⟨.polynomial 108, [65, 36, 17], ⟨245, true, (343003/1000000)⟩⟩, ⟨.polynomial 68, [66, 6, 59], ⟨247, true, (395009/1000000)⟩⟩, ⟨.polynomial 100, [67, 6, 17], ⟨249, true, (29939/62500)⟩⟩, ⟨.polynomial 110, [45, 37, 20], ⟨345, true, (157099/500000)⟩⟩, ⟨.polynomial 72, [64, 37, 18], ⟨139, true, (83969/250000)⟩⟩, ⟨.polynomial 74, [63, 62, 16], ⟨478, true, (70949/200000)⟩⟩]
def state110 : List Endpoint := [⟨478, true, (70949/200000)⟩, ⟨139, true, (83969/250000)⟩, ⟨345, true, (157099/500000)⟩, ⟨249, true, (29939/62500)⟩, ⟨247, true, (395009/1000000)⟩, ⟨245, true, (343003/1000000)⟩, ⟨58, true, (504361/1000000)⟩, ⟨14, true, (63143/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 5, [28, 68, 73, 69, 32], ⟨234, true, (25359/200000)⟩⟩, ⟨.polynomial 5, [29, 69, 74, 70, 36], ⟨138, true, (65047/500000)⟩⟩, ⟨.polynomial 112, [10, 73, 81, 7, 61], ⟨456, true, (48027/500000)⟩⟩, ⟨.polynomial 6, [10, 74, 82, 75, 62], ⟨146, true, (34023/250000)⟩⟩, ⟨.polynomial 101, [83, 7, 40, 75, 63], ⟨469, true, (29753/250000)⟩⟩, ⟨.polynomial 122, [4, 1, 76, 74, 63], ⟨346, true, (93323/1000000)⟩⟩, ⟨.polynomial 102, [8, 51, 75, 71, 62], ⟨145, true, (2799/20000)⟩⟩, ⟨.polynomial 13, [9, 69, 74, 72, 60], ⟨359, true, (257981/1000000)⟩⟩]
def state111 : List Endpoint := [⟨359, true, (257981/1000000)⟩, ⟨145, true, (2799/20000)⟩, ⟨346, true, (93323/1000000)⟩, ⟨469, true, (29753/250000)⟩, ⟨146, true, (34023/250000)⟩, ⟨456, true, (48027/500000)⟩, ⟨138, true, (65047/500000)⟩, ⟨234, true, (25359/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨359, true, (257981/1000000)⟩, ⟨145, true, (2799/20000)⟩, ⟨346, true, (93323/1000000)⟩, ⟨469, true, (29753/250000)⟩, ⟨146, true, (34023/250000)⟩, ⟨456, true, (48027/500000)⟩, ⟨138, true, (65047/500000)⟩, ⟨478, true, (70949/200000)⟩, ⟨139, true, (83969/250000)⟩, ⟨247, true, (395009/1000000)⟩, ⟨58, true, (504361/1000000)⟩, ⟨45, true, (184829/500000)⟩, ⟨34, true, (95621/200000)⟩, ⟨147, true, (25943/200000)⟩, ⟨156, true, (184021/1000000)⟩, ⟨457, false, (342741/1000000)⟩, ⟨368, true, (96843/1000000)⟩, ⟨578, true, (24801/100000)⟩, ⟨179, true, (12213/100000)⟩, ⟨136, false, (148783/250000)⟩, ⟨56, false, (291541/500000)⟩, ⟨135, false, (171461/250000)⟩, ⟨134, false, (430129/500000)⟩, ⟨123, true, (6329/50000)⟩, ⟨257, true, (4421/31250)⟩, ⟨258, true, (106677/500000)⟩, ⟨24, true, (471849/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1212947/3137500)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 14, 16, 17, 21, 22, 23, 24, 26, 28, 32, 33, 34, 35, 36, 37, 39, 46, 61, 62, 63, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 123, [23, 13, 42, 36, 22], ⟨127, true, (2941/31250)⟩⟩, ⟨.polynomial 78, [40, 34, 9, 2, 22], ⟨149, true, (162643/1000000)⟩⟩, ⟨.polynomial 79, [41, 33, 38, 6, 21], ⟨147, true, (32429/250000)⟩⟩, ⟨.polynomial 103, [51, 27, 50, 12, 18], ⟨27, true, (145569/1000000)⟩⟩, ⟨.polynomial 80, [52, 21, 51, 11, 19], ⟨78, true, (5111/31250)⟩⟩, ⟨.polynomial 82, [38, 53, 3, 52, 40, 50, 32], ⟨79, true, (2649/25000)⟩⟩, ⟨.polynomial 120, [45, 38, 12, 11, 44, 20, 34], ⟨356, true, (125037/1000000)⟩⟩, ⟨.polynomial 28, [33, 39, 48, 17, 56, 32, 36], ⟨26, true, (143081/500000)⟩⟩]
def state112 : List Endpoint := [⟨26, true, (143081/500000)⟩, ⟨356, true, (125037/1000000)⟩, ⟨79, true, (2649/25000)⟩, ⟨78, true, (5111/31250)⟩, ⟨27, true, (145569/1000000)⟩, ⟨147, true, (32429/250000)⟩, ⟨149, true, (162643/1000000)⟩, ⟨127, true, (2941/31250)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 32, [20, 40, 19, 24, 58, 42, 38], ⟨68, true, (279271/1000000)⟩⟩, ⟨.polynomial 33, [10, 25, 46, 43, 48, 41, 39], ⟨168, true, (137333/500000)⟩⟩, ⟨.polynomial 88, [43, 44, 8, 42, 45, 0, 37], ⟨689, true, (40293/250000)⟩⟩, ⟨.polynomial 37, [3, 60, 52], ⟨24, true, (236081/500000)⟩⟩, ⟨.polynomial 38, [8, 59, 36], ⟨25, true, (380041/1000000)⟩⟩, ⟨.polynomial 125, [9, 7, 53], ⟨29, true, (344529/1000000)⟩⟩, ⟨.polynomial 41, [62, 59, 11], ⟨14, true, (78929/250000)⟩⟩, ⟨.polynomial 42, [64, 6, 49], ⟨48, true, (465271/1000000)⟩⟩]
def state113 : List Endpoint := [⟨48, true, (465271/1000000)⟩, ⟨14, true, (78929/250000)⟩, ⟨29, true, (344529/1000000)⟩, ⟨25, true, (380041/1000000)⟩, ⟨24, true, (236081/500000)⟩, ⟨689, true, (40293/250000)⟩, ⟨168, true, (137333/500000)⟩, ⟨68, true, (279271/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨48, true, (465271/1000000)⟩, ⟨14, true, (78929/250000)⟩, ⟨29, true, (344529/1000000)⟩, ⟨25, true, (380041/1000000)⟩, ⟨24, true, (236081/500000)⟩, ⟨689, true, (40293/250000)⟩, ⟨68, true, (279271/1000000)⟩, ⟨356, true, (125037/1000000)⟩, ⟨78, true, (5111/31250)⟩, ⟨127, true, (2941/31250)⟩, ⟨359, true, (257981/1000000)⟩, ⟨346, true, (93323/1000000)⟩, ⟨469, true, (29753/250000)⟩, ⟨146, true, (34023/250000)⟩, ⟨456, true, (48027/500000)⟩, ⟨179, true, (12213/100000)⟩, ⟨56, false, (291541/500000)⟩, ⟨145, false, (153/500)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 7, 9, 11, 15, 16, 18, 19, 20, 21, 34, 36, 43, 47, 48, 49, 50, 54, 55, 56, 58, 59, 60, 61, 62, 65, 67] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 124, [9, 24, 15], ⟨129, true, (154621/500000)⟩⟩, ⟨.polynomial 46, [12, 8, 15], ⟨345, true, (157207/500000)⟩⟩, ⟨.polynomial 117, [16, 23, 21], ⟨458, true, (141027/500000)⟩⟩, ⟨.polynomial 126, [24, 15, 8], ⟨489, true, (5831/15625)⟩⟩, ⟨.polynomial 96, [33, 20], ⟨15, true, (119977/1000000)⟩⟩]
def state114 : List Endpoint := [⟨15, true, (119977/1000000)⟩, ⟨489, true, (5831/15625)⟩, ⟨458, true, (141027/500000)⟩, ⟨345, true, (157207/500000)⟩, ⟨129, true, (154621/500000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-465271/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [((342793/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-257981/1000000),[])]
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((358973/500000),[]), (1,[3, 10])]
def factor5 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-5831/15625),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-34023/250000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-279271/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-5111/31250),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-125037/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor24 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation28
def terms : SignedPoly := earSupportTerms (5,1,0,6,4) true (34774609/25000000)
end CoordinateRelation28
def factor28 : Polynomial := [((-27124609/25000000),[4, 7]), ((27124609/25000000),[3, 4]), ((-153/500),[7]), ((27124609/25000000),[6]), ((-27124609/25000000),[]), ((153/500),[3, 6]), ((34774609/25000000),[5]), ((-34774609/25000000),[5, 6])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-236081/500000),[])]
def factor31 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-380041/1000000),[])]
def factor32 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-344529/1000000),[])]
def factor33 : Polynomial := [(1,[5]), (-1,[0]), ((-78929/250000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor37 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-154621/500000),[])]
def factor38 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (465271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((465271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨345, true, (157207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((157207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (257981/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((257981/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (141027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((141027/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (5831/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((5831/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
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
  · have he := hb (⟨16, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (34023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((34023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (279271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((279271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (5111/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((5111/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (125037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((125037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 1 0 6 4 true (3463/10000) (2641/5000) (3049/10000) (34774609/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (3463/10000) (119977/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨15, true, (119977/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨16, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨46, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    have hU := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,6)) :=
      Bracket.read_sound (b := (4,5,6)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,6)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (236081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((236081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (380041/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((380041/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (344529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((344529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (78929/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((78929/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (154621/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((154621/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((308793/1000000),(17911/40000)), ((261047/1000000),(22341/62500)), ((353687/500000),(803783/1000000)), ((318673/500000),(336819/500000)), ((73597/125000),(336819/500000)), ((743221/1000000),(16619/20000)), ((138563/200000),(220/251)), ((50347/125000),(26301/40000)), ((131459/1000000),(226663/500000)), ((287057/1000000),(177829/250000)), ((183973/200000),1), ((85677/500000),(208367/1000000)), ((36087/125000),(11141/25000)), ((6157/8000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((267153/500000),(220/251)), ((73597/125000),(220/251)), ((26747/50000),(336819/500000)), ((26747/50000),(220/251)), ((313297/500000),(220/251)), ((28167/100000),(740737/1000000)), ((31/251),(241291/500000)), ((6683/25000),(149851/200000)), ((706031/1000000),1), ((31/251),(174037/500000)), ((31/251),(552613/1000000)), ((706031/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(73597/125000)⟩, ⟨0,11,false,(51403/125000)⟩, ⟨1,10,true,(706031/1000000)⟩, ⟨2,4,false,(395623/500000)⟩, ⟨3,12,false,(279163/500000)⟩, ⟨4,4,false,(336819/500000)⟩, ⟨4,11,false,(174037/500000)⟩, ⟨5,12,false,(552613/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(512637/1000000)), ((31/251),(31657/55000)), ((267153/500000),(220/251)), ((73597/125000),(220/251)), ((26747/50000),(336819/500000)), ((26747/50000),(16619/20000)), ((313297/500000),(220/251)), ((50347/125000),(367389/500000)), ((131459/1000000),(241291/500000)), ((6683/25000),(177829/250000)), ((706031/1000000),1), ((31/251),(174037/500000)), ((31/251),(7401/15625)), ((758261/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(16619/20000)⟩, ⟨6,12,false,(7401/15625)⟩, ⟨6,13,true,(758261/1000000)⟩, ⟨7,0,false,(512637/1000000)⟩, ⟨8,8,true,(131459/1000000)⟩, ⟨9,9,false,(177829/250000)⟩, ⟨10,7,false,(367389/500000)⟩, ⟨11,7,true,(50347/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(512637/1000000)), ((31/251),(31657/55000)), ((26747/50000),(868541/1000000)), ((73597/125000),(16619/20000)), ((26747/50000),(336819/500000)), ((73597/125000),(16619/20000)), ((138563/200000),(220/251)), ((50347/125000),(367389/500000)), ((131459/1000000),(226663/500000)), ((287057/1000000),(177829/250000)), ((706031/1000000),1), ((31/251),(174037/500000)), ((31/251),(7401/15625)), ((758261/1000000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(287057/1000000)⟩, ⟨13,8,false,(226663/500000)⟩, ⟨14,6,true,(329799/500000)⟩, ⟨15,6,true,(138563/200000)⟩, ⟨16,3,false,(16619/20000)⟩, ⟨16,5,true,(73597/125000)⟩, ⟨17,2,true,(26747/50000)⟩, ⟨18,2,false,(868541/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(17911/40000)), ((131459/1000000),(17911/40000)), ((26747/50000),(868541/1000000)), ((73597/125000),(336819/500000)), ((73597/125000),(336819/500000)), ((73597/125000),(16619/20000)), ((138563/200000),(220/251)), ((50347/125000),(709283/1000000)), ((131459/1000000),(226663/500000)), ((287057/1000000),(177829/250000)), ((706031/1000000),1), ((31/251),(174037/500000)), ((131459/1000000),(111871/250000)), ((758261/1000000),1)]
def cutGroup3 : List Cut := [⟨19,12,false,(111871/250000)⟩, ⟨20,12,true,(131459/1000000)⟩, ⟨21,1,true,(131459/1000000)⟩, ⟨22,3,false,(336819/500000)⟩, ⟨22,4,true,(73597/125000)⟩, ⟨23,1,false,(17911/40000)⟩, ⟨24,0,false,(17911/40000)⟩, ⟨25,7,false,(709283/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((308793/1000000),(17911/40000)), ((261047/1000000),(17911/40000)), ((73597/125000),(803783/1000000)), ((73597/125000),(336819/500000)), ((73597/125000),(336819/500000)), ((73597/125000),(16619/20000)), ((138563/200000),(220/251)), ((50347/125000),(26301/40000)), ((131459/1000000),(226663/500000)), ((287057/1000000),(177829/250000)), ((706031/1000000),1), ((31/251),(174037/500000)), ((131459/1000000),(111871/250000)), ((6157/8000),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(803783/1000000)⟩, ⟨27,2,true,(73597/125000)⟩, ⟨28,7,false,(26301/40000)⟩, ⟨29,0,true,(69163/500000)⟩, ⟨30,0,true,(308793/1000000)⟩, ⟨31,1,true,(17747/125000)⟩, ⟨32,1,true,(261047/1000000)⟩, ⟨32,13,true,(6157/8000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((308793/1000000),(17911/40000)), ((261047/1000000),(22341/62500)), ((353687/500000),(803783/1000000)), ((73597/125000),(336819/500000)), ((73597/125000),(336819/500000)), ((701193/1000000),(16619/20000)), ((138563/200000),(220/251)), ((50347/125000),(26301/40000)), ((131459/1000000),(226663/500000)), ((287057/1000000),(177829/250000)), ((706031/1000000),1), ((85677/500000),(208367/1000000)), ((36087/125000),(111871/250000)), ((6157/8000),1)]
def cutGroup5 : List Cut := [⟨0,11,false,(208367/1000000)⟩, ⟨33,5,true,(624509/1000000)⟩, ⟨34,12,true,(178107/1000000)⟩, ⟨35,1,false,(22341/62500)⟩, ⟨35,2,true,(353687/500000)⟩, ⟨35,11,true,(85677/500000)⟩, ⟨36,5,true,(701193/1000000)⟩, ⟨37,12,true,(36087/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨1,10,true,(183973/200000)⟩, ⟨38,3,true,(318673/500000)⟩, ⟨38,5,true,(743221/1000000)⟩, ⟨3,12,false,(11141/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor4.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor4 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  exact coordinate_false p hbox hs hstate114


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmppmmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmmm
