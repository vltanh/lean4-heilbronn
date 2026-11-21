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

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmmmp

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

def facts : List SFact := [Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true] ++ base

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
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (23253/50000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5843477/12550000)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3230022531043/12550000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (763275273/7875125000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (23253/50000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,8) false (5843477/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5843477/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,5,8) false (2600931593/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2600931593/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3230022531043/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3230022531043/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13366128799/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13366128799/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (763275273/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-763275273/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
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
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 68, 50], ⟨24, true, (141461/500000)⟩⟩, ⟨.polynomial 1, [14, 66, 59], ⟨578, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [12, 52, 32], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [8, 44, 33], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [81, 68, 80, 75, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [72, 69, 71, 70, 19], ⟨78, true, (2154/15625)⟩⟩, ⟨.polynomial 6, [83, 57, 81, 62, 25], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [84, 44, 79, 60, 22], ⟨235, true, (847/6250)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (847/6250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨78, true, (2154/15625)⟩, ⟨28, true, (103239/1000000)⟩, ⟨136, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨578, false, (138099/200000)⟩, ⟨24, true, (141461/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 48, 61, 50, 10], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [78, 59, 77, 60, 28], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [62, 35, 57, 41, 10], ⟨259, true, (124503/1000000)⟩⟩, ⟨.polynomial 11, [54, 36, 50, 42, 11], ⟨359, true, (40677/250000)⟩⟩, ⟨.polynomial 12, [51, 35, 50, 38, 15], ⟨156, true, (79097/500000)⟩⟩, ⟨.polynomial 13, [64, 38, 58, 47, 22], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 14, [65, 35, 60, 4, 11], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 15, [54, 36, 50, 2, 11], ⟨157, true, (18663/200000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (18663/200000)⟩, ⟨147, true, (22227/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨156, true, (79097/500000)⟩, ⟨359, true, (40677/250000)⟩, ⟨259, true, (124503/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨234, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 53, 80, 69, 24], ⟨38, true, (113053/1000000)⟩⟩, ⟨.polynomial 17, [81, 37, 11, 40, 15], ⟨68, true, (112039/1000000)⟩⟩, ⟨.polynomial 18, [57, 62, 43, 72, 6, 64, 19], ⟨257, true, (4261/40000)⟩⟩, ⟨.polynomial 19, [89, 63, 84, 67, 86, 8, 36], ⟨457, true, (4411/40000)⟩⟩, ⟨.polynomial 20, [19, 58, 70, 92, 88, 12, 26], ⟨26, true, (190419/1000000)⟩⟩, ⟨.polynomial 21, [94, 9, 65, 93, 78, 13, 38], ⟨357, true, (134529/1000000)⟩⟩, ⟨.polynomial 22, [72, 0, 51, 14, 71, 60, 28], ⟨267, true, (54863/500000)⟩⟩, ⟨.polynomial 23, [48, 64, 9, 61, 54, 59, 23], ⟨369, true, (97977/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (97977/1000000)⟩, ⟨267, true, (54863/500000)⟩, ⟨357, true, (134529/1000000)⟩, ⟨26, true, (190419/1000000)⟩, ⟨457, true, (4411/40000)⟩, ⟨257, true, (4261/40000)⟩, ⟨68, true, (112039/1000000)⟩, ⟨38, true, (113053/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 14, 62, 75, 79, 58, 29], ⟨256, true, (107017/1000000)⟩⟩, ⟨.polynomial 25, [97, 45, 62, 84, 8, 49, 38], ⟨367, true, (98299/1000000)⟩⟩, ⟨.polynomial 26, [69, 47, 60, 0, 65, 55, 31], ⟨567, true, (50091/500000)⟩⟩, ⟨.polynomial 27, [104, 49, 19, 84, 99, 71, 45], ⟨379, true, (51413/500000)⟩⟩, ⟨.polynomial 28, [7, 96, 78], ⟨24, true, (376419/1000000)⟩⟩, ⟨.polynomial 29, [96, 94, 9], ⟨45, true, (11851/40000)⟩⟩, ⟨.polynomial 30, [97, 91, 15], ⟨14, true, (59427/200000)⟩⟩, ⟨.polynomial 31, [96, 90, 4], ⟨56, true, (143091/500000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (143091/500000)⟩, ⟨14, true, (59427/200000)⟩, ⟨45, true, (11851/40000)⟩, ⟨24, true, (376419/1000000)⟩, ⟨379, true, (51413/500000)⟩, ⟨567, true, (50091/500000)⟩, ⟨367, true, (98299/1000000)⟩, ⟨256, true, (107017/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨56, true, (143091/500000)⟩, ⟨14, true, (59427/200000)⟩, ⟨45, true, (11851/40000)⟩, ⟨24, true, (376419/1000000)⟩, ⟨379, true, (51413/500000)⟩, ⟨367, true, (98299/1000000)⟩, ⟨256, true, (107017/1000000)⟩, ⟨369, true, (97977/1000000)⟩, ⟨267, true, (54863/500000)⟩, ⟨26, true, (190419/1000000)⟩, ⟨257, true, (4261/40000)⟩, ⟨68, true, (112039/1000000)⟩, ⟨38, true, (113053/1000000)⟩, ⟨157, true, (18663/200000)⟩, ⟨359, true, (40677/250000)⟩, ⟨259, true, (124503/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (847/6250)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5843477/12550000)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 20, 21, 23, 24, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 85, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 104, 105, 107, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58, 6, 44], ⟨245, true, (293017/1000000)⟩⟩, ⟨.polynomial 33, [59, 9, 42], ⟨247, true, (147863/500000)⟩⟩, ⟨.polynomial 34, [53, 7, 43], ⟨347, true, (284299/1000000)⟩⟩, ⟨.polynomial 35, [49, 8, 39], ⟨136, true, (284299/1000000)⟩⟩, ⟨.polynomial 36, [5, 33], ⟨15, true, (1331/12500)⟩⟩, ⟨.polynomial 37, [57], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 38, [59], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [41, 65, 77, 16, 80, 32], ⟨126, false, (627687/1000000)⟩⟩]
def state4 : List Endpoint := [⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (1331/12500)⟩, ⟨136, true, (284299/1000000)⟩, ⟨347, true, (284299/1000000)⟩, ⟨247, true, (147863/500000)⟩, ⟨245, true, (293017/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [42, 66, 78, 17, 9, 67], ⟨146, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [43, 67, 79, 18, 75, 24, 51], ⟨569, true, (48623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [43, 20, 78, 82, 73, 65, 48], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [43, 65, 72, 83, 13, 10, 53], ⟨457, true, (79081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [44, 66, 73, 84, 12, 18, 2], ⟨567, true, (16169/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [42, 1, 81, 82, 87, 29, 30], ⟨237, true, (50563/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [43, 2, 82, 83, 42, 57], ⟨578, false, (76869/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 52, 26, 15, 89, 32, 75], ⟨236, true, (19687/200000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (19687/200000)⟩, ⟨578, false, (76869/125000)⟩, ⟨237, true, (50563/500000)⟩, ⟨567, true, (16169/125000)⟩, ⟨457, true, (79081/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨569, true, (48623/500000)⟩, ⟨146, true, (133587/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [42, 60, 22, 74, 49, 45], ⟨56, false, (293381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [43, 61, 23, 75, 77, 67, 64], ⟨368, true, (14919/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [10, 54, 26, 74, 77, 9], ⟨147, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [42, 8, 73, 75, 36, 68, 33], ⟨357, true, (204401/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [43, 9, 74, 76, 4, 16, 27], ⟨367, true, (8011/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [43, 65, 69, 72, 7, 19, 31], ⟨267, true, (28219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [43, 3, 68, 19, 96, 25, 95], ⟨27, true, (1923/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [44, 4, 69, 20, 44], ⟨347, false, (330439/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (330439/500000)⟩, ⟨27, true, (1923/15625)⟩, ⟨267, true, (28219/200000)⟩, ⟨367, true, (8011/62500)⟩, ⟨357, true, (204401/1000000)⟩, ⟨147, true, (122617/1000000)⟩, ⟨368, true, (14919/125000)⟩, ⟨56, false, (293381/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 5, 70, 21, 38, 66, 62], ⟨579, true, (102751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [1, 66, 4, 76, 74, 70, 38], ⟨156, true, (6451/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [2, 67, 5, 77, 40, 68, 1], ⟨569, true, (104181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [20, 40, 73, 7, 49, 21], ⟨457, false, (180077/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,4, true⟩, [47, 65, 10, 76, 50, 78], ⟨346, false, (65221/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [48, 66, 11, 77, 22, 47], ⟨136, false, (570799/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 66, 9, 76, 51, 1], ⟨347, false, (633387/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 67, 10, 77, 83, 22], ⟨147, true, (67419/500000)⟩⟩]
def state7 : List Endpoint := [⟨147, true, (67419/500000)⟩, ⟨347, false, (633387/1000000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨457, false, (180077/500000)⟩, ⟨569, true, (104181/1000000)⟩, ⟨156, true, (6451/40000)⟩, ⟨579, true, (102751/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [2, 68, 11, 78, 81, 6], ⟨157, true, (22677/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [3, 69, 12, 79, 47, 71, 6], ⟨579, true, (106179/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [19, 69, 71, 21, 51, 20, 94], ⟨236, true, (100659/1000000)⟩⟩, ⟨.polynomial 39, [94, 58], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 40, [13, 104, 46], ⟨25, true, (322597/1000000)⟩⟩, ⟨.polynomial 41, [106, 105, 25], ⟨45, true, (172081/500000)⟩⟩, ⟨.polynomial 42, [107, 102, 6], ⟨14, true, (160419/500000)⟩⟩, ⟨.polynomial 43, [107, 101, 26], ⟨56, true, (39419/125000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (39419/125000)⟩, ⟨14, true, (160419/500000)⟩, ⟨45, true, (172081/500000)⟩, ⟨25, true, (322597/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (100659/1000000)⟩, ⟨579, true, (106179/1000000)⟩, ⟨157, true, (22677/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, true, (39419/125000)⟩, ⟨14, true, (160419/500000)⟩, ⟨45, true, (172081/500000)⟩, ⟨25, true, (322597/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (100659/1000000)⟩, ⟨579, true, (106179/1000000)⟩, ⟨157, true, (22677/200000)⟩, ⟨347, false, (633387/1000000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨457, false, (180077/500000)⟩, ⟨27, true, (1923/15625)⟩, ⟨267, true, (28219/200000)⟩, ⟨367, true, (8011/62500)⟩, ⟨368, true, (14919/125000)⟩, ⟨56, false, (293381/500000)⟩, ⟨578, false, (76869/125000)⟩, ⟨567, true, (16169/125000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (1331/12500)⟩, ⟨245, true, (293017/1000000)⟩, ⟨24, true, (376419/1000000)⟩, ⟨379, true, (51413/500000)⟩, ⟨38, true, (113053/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 17, 18, 19, 22, 23, 25, 27, 29, 33, 34, 35, 39, 43, 44, 52, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [63, 13, 49], ⟨247, true, (65419/200000)⟩⟩, ⟨.polynomial 45, [62, 61, 20], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 46, [59, 16, 51], ⟨347, true, (4909/15625)⟩⟩, ⟨.polynomial 47, [57, 18, 48], ⟨358, true, (38169/125000)⟩⟩, ⟨.polynomial 48, [57, 18, 48], ⟨136, true, (4909/15625)⟩⟩, ⟨.polynomial 49, [58, 30, 24], ⟨139, true, (62779/200000)⟩⟩, ⟨.polynomial 50, [24, 51, 49], ⟨578, true, (39419/125000)⟩⟩, ⟨.polynomial 4, [83, 77, 10, 33, 46], ⟨28, true, (57623/500000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (57623/500000)⟩, ⟨578, true, (39419/125000)⟩, ⟨139, true, (62779/200000)⟩, ⟨136, true, (4909/15625)⟩, ⟨358, true, (38169/125000)⟩, ⟨347, true, (4909/15625)⟩, ⟨129, true, (304069/1000000)⟩, ⟨247, true, (65419/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [84, 72, 83, 35, 50], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 7, [85, 5, 83, 74, 47], ⟨235, true, (13991/100000)⟩⟩, ⟨.polynomial 8, [1, 66, 75, 68, 38], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 9, [12, 74, 84, 75, 53], ⟨146, true, (68391/500000)⟩⟩, ⟨.polynomial 51, [14, 58, 34, 62, 33], ⟨59, true, (136959/1000000)⟩⟩, ⟨.polynomial 10, [36, 59, 75, 63, 34], ⟨259, true, (193481/1000000)⟩⟩, ⟨.polynomial 11, [73, 60, 69, 64, 35], ⟨359, true, (61821/250000)⟩⟩, ⟨.polynomial 52, [73, 61, 9, 67, 35], ⟨149, true, (71643/500000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (71643/500000)⟩, ⟨359, true, (61821/250000)⟩, ⟨259, true, (193481/1000000)⟩, ⟨59, true, (136959/1000000)⟩, ⟨146, true, (68391/500000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (13991/100000)⟩, ⟨123, true, (108073/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [74, 60, 69, 4, 25], ⟨147, true, (67679/500000)⟩⟩, ⟨.polynomial 54, [89, 10, 88, 64, 28], ⟨78, true, (6139/40000)⟩⟩, ⟨.polynomial 16, [10, 14, 88, 83, 51], ⟨38, true, (30197/250000)⟩⟩, ⟨.polynomial 55, [18, 6, 79, 21, 23, 90, 60], ⟨479, true, (163131/1000000)⟩⟩, ⟨.polynomial 56, [66, 92, 4, 91, 70, 88, 41], ⟨79, true, (100077/1000000)⟩⟩, ⟨.polynomial 57, [27, 13, 81, 91, 7, 3, 57], ⟨257, true, (30369/250000)⟩⟩, ⟨.polynomial 20, [46, 76, 85, 96, 95, 12, 53], ⟨26, true, (104991/500000)⟩⟩, ⟨.polynomial 23, [69, 80, 7, 77, 73, 18, 44], ⟨369, true, (167297/1000000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (167297/1000000)⟩, ⟨26, true, (104991/500000)⟩, ⟨257, true, (30369/250000)⟩, ⟨79, true, (100077/1000000)⟩, ⟨479, true, (163131/1000000)⟩, ⟨38, true, (30197/250000)⟩, ⟨78, true, (6139/40000)⟩, ⟨147, true, (67679/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [14, 12, 78, 88, 29, 76, 54], ⟨256, true, (54827/500000)⟩⟩, ⟨.polynomial 58, [14, 44, 83, 85, 16, 5, 59], ⟨379, true, (108313/1000000)⟩⟩, ⟨.polynomial 28, [3, 99, 89], ⟨24, true, (197991/500000)⟩⟩, ⟨.polynomial 30, [99, 95, 10], ⟨14, true, (160679/500000)⟩⟩, ⟨.polynomial 32, [91, 3, 79], ⟨245, true, (147827/500000)⟩⟩, ⟨.polynomial 59, [98, 45], ⟨15, true, (59487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [72, 93, 103, 7, 2, 94], ⟨146, true, (34213/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [73, 94, 104, 8, 18, 17, 81], ⟨569, true, (28117/250000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (28117/250000)⟩, ⟨146, true, (34213/250000)⟩, ⟨15, true, (59487/500000)⟩, ⟨245, true, (147827/500000)⟩, ⟨14, true, (160679/500000)⟩, ⟨24, true, (197991/500000)⟩, ⟨379, true, (108313/1000000)⟩, ⟨256, true, (54827/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [73, 10, 103, 44, 99, 30, 78], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [73, 93, 12, 45, 107, 23, 18], ⟨357, true, (113303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 94, 13, 46, 36, 5, 84], ⟨457, true, (168817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 95, 14, 47, 35, 10, 3], ⟨567, true, (143491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [73, 1, 107, 108, 112, 25, 26], ⟨237, true, (50893/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [72, 88, 12, 100, 102, 93, 33], ⟨368, true, (61543/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [70, 5, 98, 99, 43, 33, 14], ⟨367, true, (5837/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [70, 90, 93, 96, 2, 38, 17], ⟨267, true, (37687/250000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (37687/250000)⟩, ⟨367, true, (5837/40000)⟩, ⟨368, true, (61543/500000)⟩, ⟨237, true, (50893/500000)⟩, ⟨567, true, (143491/1000000)⟩, ⟨457, true, (168817/1000000)⟩, ⟨357, true, (113303/500000)⟩, ⟨179, true, (15181/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨267, true, (37687/250000)⟩, ⟨367, true, (5837/40000)⟩, ⟨368, true, (61543/500000)⟩, ⟨237, true, (50893/500000)⟩, ⟨567, true, (143491/1000000)⟩, ⟨457, true, (168817/1000000)⟩, ⟨357, true, (113303/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨146, true, (34213/250000)⟩, ⟨15, true, (59487/500000)⟩, ⟨245, true, (147827/500000)⟩, ⟨24, true, (197991/500000)⟩, ⟨379, true, (108313/1000000)⟩, ⟨257, true, (30369/250000)⟩, ⟨38, true, (30197/250000)⟩, ⟨147, true, (67679/500000)⟩, ⟨149, true, (71643/500000)⟩, ⟨359, true, (61821/250000)⟩, ⟨234, true, (21621/200000)⟩, ⟨235, true, (13991/100000)⟩, ⟨347, true, (4909/15625)⟩, ⟨249, true, (24029/62500)⟩, ⟨157, true, (22677/200000)⟩, ⟨347, false, (633387/1000000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13366128799/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 18, 21, 23, 24, 25, 29, 30, 37, 44, 47, 48, 49, 50, 57, 60, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [31, 15, 54, 20, 77, 11, 76], ⟨27, true, (125147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [32, 16, 55, 21, 18, 52, 48], ⟨579, true, (58413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [25, 52, 3, 60, 58, 55, 24], ⟨156, true, (17757/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [26, 53, 4, 61, 20, 54, 1], ⟨569, true, (119151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [31, 26, 58, 10, 36, 32], ⟨457, false, (177623/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [29, 50, 6, 59, 64, 13], ⟨147, true, (13537/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [30, 51, 7, 60, 62, 3], ⟨157, true, (2901/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [31, 52, 8, 61, 24, 54, 3], ⟨579, true, (61199/500000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (61199/500000)⟩, ⟨157, true, (2901/25000)⟩, ⟨147, true, (13537/100000)⟩, ⟨457, false, (177623/500000)⟩, ⟨569, true, (119151/1000000)⟩, ⟨156, true, (17757/100000)⟩, ⟨579, true, (58413/500000)⟩, ⟨27, true, (125147/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [34, 52, 54, 12, 27, 11, 74], ⟨236, true, (50711/500000)⟩⟩, ⟨.polynomial 40, [8, 81, 22], ⟨25, true, (339623/1000000)⟩⟩, ⟨.polynomial 41, [83, 82, 15], ⟨45, true, (354817/1000000)⟩⟩, ⟨.polynomial 42, [84, 80, 5], ⟨14, true, (32137/100000)⟩⟩, ⟨.polynomial 43, [84, 79, 16], ⟨56, true, (329491/1000000)⟩⟩, ⟨.polynomial 44, [77, 13, 63], ⟨247, true, (84187/250000)⟩⟩, ⟨.polynomial 45, [76, 75, 21], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 46, [73, 16, 65], ⟨347, true, (13277/40000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (13277/40000)⟩, ⟨129, true, (38431/125000)⟩, ⟨247, true, (84187/250000)⟩, ⟨56, true, (329491/1000000)⟩, ⟨14, true, (32137/100000)⟩, ⟨45, true, (354817/1000000)⟩, ⟨25, true, (339623/1000000)⟩, ⟨236, true, (50711/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [71, 18, 62], ⟨358, true, (154543/500000)⟩⟩, ⟨.polynomial 48, [71, 18, 62], ⟨136, true, (13277/40000)⟩⟩, ⟨.polynomial 49, [72, 30, 25], ⟨139, true, (322761/1000000)⟩⟩, ⟨.polynomial 50, [23, 65, 63], ⟨578, true, (329491/1000000)⟩⟩, ⟨.polynomial 4, [97, 91, 10, 34, 60], ⟨28, true, (120439/1000000)⟩⟩, ⟨.polynomial 6, [98, 86, 97, 39, 64], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 7, [99, 5, 97, 88, 61], ⟨235, true, (35133/250000)⟩⟩, ⟨.polynomial 8, [1, 80, 89, 82, 52], ⟨234, true, (10811/100000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (10811/100000)⟩, ⟨235, true, (35133/250000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨28, true, (120439/1000000)⟩, ⟨578, true, (329491/1000000)⟩, ⟨139, true, (322761/1000000)⟩, ⟨136, true, (13277/40000)⟩, ⟨358, true, (154543/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [12, 88, 98, 89, 67], ⟨146, true, (68427/500000)⟩⟩, ⟨.polynomial 60, [85, 41, 84, 76, 55], ⟨145, true, (126573/1000000)⟩⟩, ⟨.polynomial 51, [15, 73, 35, 77, 54], ⟨59, true, (28799/200000)⟩⟩, ⟨.polynomial 10, [37, 74, 90, 78, 55], ⟨259, true, (97141/500000)⟩⟩, ⟨.polynomial 52, [87, 75, 9, 2, 55], ⟨149, true, (73089/500000)⟩⟩, ⟨.polynomial 54, [102, 9, 101, 77, 24], ⟨78, true, (159297/1000000)⟩⟩, ⟨.polynomial 16, [9, 13, 101, 96, 64], ⟨38, true, (123253/1000000)⟩⟩, ⟨.polynomial 55, [17, 4, 92, 20, 52, 103, 73], ⟨479, true, (169917/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (169917/1000000)⟩, ⟨38, true, (123253/1000000)⟩, ⟨78, true, (159297/1000000)⟩, ⟨149, true, (73089/500000)⟩, ⟨259, true, (97141/500000)⟩, ⟨59, true, (28799/200000)⟩, ⟨145, true, (126573/1000000)⟩, ⟨146, true, (68427/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [79, 105, 3, 104, 83, 101, 60], ⟨79, true, (25239/250000)⟩⟩, ⟨.polynomial 57, [25, 12, 94, 104, 5, 3, 70], ⟨257, true, (31441/250000)⟩⟩, ⟨.polynomial 20, [45, 89, 98, 109, 108, 11, 66], ⟨26, true, (3344/15625)⟩⟩, ⟨.polynomial 23, [82, 93, 6, 90, 86, 17, 63], ⟨369, true, (17357/100000)⟩⟩, ⟨.polynomial 24, [13, 11, 91, 101, 27, 10, 67], ⟨256, true, (4409/40000)⟩⟩, ⟨.polynomial 58, [13, 44, 96, 98, 15, 5, 72], ⟨379, true, (54787/500000)⟩⟩, ⟨.polynomial 61, [98, 45, 12, 0, 97, 30, 65], ⟨479, true, (92023/500000)⟩⟩, ⟨.polynomial 28, [4, 113, 103], ⟨24, true, (25001/62500)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (25001/62500)⟩, ⟨479, true, (92023/500000)⟩, ⟨379, true, (54787/500000)⟩, ⟨256, true, (4409/40000)⟩, ⟨369, true, (17357/100000)⟩, ⟨26, true, (3344/15625)⟩, ⟨257, true, (31441/250000)⟩, ⟨79, true, (25239/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨24, true, (25001/62500)⟩, ⟨479, true, (92023/500000)⟩, ⟨379, true, (54787/500000)⟩, ⟨256, true, (4409/40000)⟩, ⟨369, true, (17357/100000)⟩, ⟨257, true, (31441/250000)⟩, ⟨79, true, (25239/250000)⟩, ⟨38, true, (123253/1000000)⟩, ⟨149, true, (73089/500000)⟩, ⟨145, true, (126573/1000000)⟩, ⟨146, true, (68427/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨235, true, (35133/250000)⟩, ⟨136, true, (13277/40000)⟩, ⟨358, true, (154543/500000)⟩, ⟨347, true, (13277/40000)⟩, ⟨129, true, (38431/125000)⟩, ⟨56, true, (329491/1000000)⟩, ⟨14, true, (32137/100000)⟩, ⟨45, true, (354817/1000000)⟩, ⟨236, true, (50711/500000)⟩, ⟨579, true, (61199/500000)⟩, ⟨157, true, (2901/25000)⟩, ⟨147, true, (13537/100000)⟩, ⟨569, true, (119151/1000000)⟩, ⟨27, true, (125147/1000000)⟩, ⟨359, true, (61821/250000)⟩, ⟨347, false, (633387/1000000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 9, 11, 14, 15, 16, 17, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 36, 39, 57, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [64, 3, 54], ⟨245, true, (11849/40000)⟩⟩, ⟨.polynomial 62, [12], ⟨123, true, (10811/100000)⟩⟩, ⟨.polynomial 37, [11], ⟨134, false, (873427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [47, 8, 75, 28, 71, 19, 52], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [47, 65, 10, 29, 79, 16, 30], ⟨357, true, (227379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [48, 66, 11, 30, 24, 4, 58], ⟨457, true, (42737/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [49, 67, 12, 31, 23, 9, 30], ⟨567, true, (147593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [47, 1, 79, 80, 84, 18, 19], ⟨237, true, (163/1600)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (163/1600)⟩, ⟨567, true, (147593/1000000)⟩, ⟨457, true, (42737/250000)⟩, ⟨357, true, (227379/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨134, false, (873427/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨245, true, (11849/40000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [46, 62, 11, 72, 74, 65, 22], ⟨368, true, (24723/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [44, 5, 70, 71, 29, 22, 13], ⟨367, true, (150323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 33, 65, 25, 87, 10, 86], ⟨27, true, (12569/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [38, 63, 1, 69, 37, 64, 32], ⟨569, true, (119969/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [43, 34, 67, 7, 46, 44], ⟨457, false, (14203/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [41, 60, 3, 68, 10, 42], ⟨347, false, (631319/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [42, 61, 4, 69, 40, 63, 2], ⟨579, true, (122531/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [45, 61, 63, 8, 27, 7, 81], ⟨236, true, (10153/100000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (10153/100000)⟩, ⟨579, true, (122531/1000000)⟩, ⟨347, false, (631319/1000000)⟩, ⟨457, false, (14203/40000)⟩, ⟨569, true, (119969/1000000)⟩, ⟨27, true, (12569/100000)⟩, ⟨367, true, (150323/1000000)⟩, ⟨368, true, (24723/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [5, 88, 21], ⟨25, true, (172227/500000)⟩⟩, ⟨.polynomial 41, [90, 89, 11], ⟨45, true, (89237/250000)⟩⟩, ⟨.polynomial 43, [90, 85, 11], ⟨56, true, (333593/1000000)⟩⟩, ⟨.polynomial 45, [81, 80, 15], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 46, [78, 10, 72], ⟨347, true, (336323/1000000)⟩⟩, ⟨.polynomial 47, [77, 12, 69], ⟨358, true, (61923/200000)⟩⟩, ⟨.polynomial 48, [77, 12, 69], ⟨136, true, (336323/1000000)⟩⟩, ⟨.polynomial 49, [78, 25, 19], ⟨139, true, (324477/1000000)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (324477/1000000)⟩, ⟨136, true, (336323/1000000)⟩, ⟨358, true, (61923/200000)⟩, ⟨347, true, (336323/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨56, true, (333593/1000000)⟩, ⟨45, true, (89237/250000)⟩, ⟨25, true, (172227/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [17, 72, 70], ⟨578, true, (333593/1000000)⟩⟩, ⟨.polynomial 4, [102, 96, 8, 32, 67], ⟨28, true, (122073/1000000)⟩⟩, ⟨.polynomial 7, [103, 4, 101, 92, 67], ⟨235, true, (7031/50000)⟩⟩, ⟨.polynomial 60, [87, 35, 86, 80, 60], ⟨145, true, (2551/20000)⟩⟩, ⟨.polynomial 10, [27, 77, 91, 81, 60], ⟨259, true, (24307/125000)⟩⟩, ⟨.polynomial 52, [88, 78, 5, 1, 60], ⟨149, true, (146919/1000000)⟩⟩, ⟨.polynomial 54, [103, 5, 102, 80, 17], ⟨78, true, (2507/15625)⟩⟩, ⟨.polynomial 16, [5, 9, 102, 97, 67], ⟨38, true, (123943/1000000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (123943/1000000)⟩, ⟨78, true, (2507/15625)⟩, ⟨149, true, (146919/1000000)⟩, ⟨259, true, (24307/125000)⟩, ⟨145, true, (2551/20000)⟩, ⟨235, true, (7031/50000)⟩, ⟨28, true, (122073/1000000)⟩, ⟨578, true, (333593/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨38, true, (123943/1000000)⟩, ⟨78, true, (2507/15625)⟩, ⟨149, true, (146919/1000000)⟩, ⟨259, true, (24307/125000)⟩, ⟨145, true, (2551/20000)⟩, ⟨235, true, (7031/50000)⟩, ⟨28, true, (122073/1000000)⟩, ⟨136, true, (336323/1000000)⟩, ⟨358, true, (61923/200000)⟩, ⟨347, true, (336323/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨56, true, (333593/1000000)⟩, ⟨45, true, (89237/250000)⟩, ⟨236, true, (10153/100000)⟩, ⟨579, true, (122531/1000000)⟩, ⟨347, false, (631319/1000000)⟩, ⟨569, true, (119969/1000000)⟩, ⟨27, true, (12569/100000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨134, false, (873427/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨24, true, (25001/62500)⟩, ⟨479, true, (92023/500000)⟩, ⟨146, true, (68427/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨14, true, (32137/100000)⟩, ⟨147, true, (13537/100000)⟩, ⟨359, true, (61821/250000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 28, 29, 30, 32, 33, 42, 43, 50, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [49, 73, 2, 72, 53, 69, 32], ⟨79, true, (101181/1000000)⟩⟩, ⟨.polynomial 57, [15, 7, 62, 72, 4, 2, 40], ⟨257, true, (63149/500000)⟩⟩, ⟨.polynomial 20, [23, 58, 66, 77, 76, 7, 36], ⟨26, true, (5371/25000)⟩⟩, ⟨.polynomial 23, [52, 61, 5, 59, 56, 10, 35], ⟨369, true, (43783/250000)⟩⟩, ⟨.polynomial 24, [9, 27, 60, 69, 17, 8, 23], ⟨256, true, (22151/200000)⟩⟩, ⟨.polynomial 58, [29, 23, 64, 66, 25, 27, 42], ⟨379, true, (111373/1000000)⟩⟩, ⟨.polynomial 61, [66, 24, 10, 0, 65, 20, 37], ⟨479, true, (184817/1000000)⟩⟩, ⟨.polynomial 28, [4, 81, 71], ⟨24, true, (10021/25000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (10021/25000)⟩, ⟨479, true, (184817/1000000)⟩, ⟨379, true, (111373/1000000)⟩, ⟨256, true, (22151/200000)⟩, ⟨369, true, (43783/250000)⟩, ⟨26, true, (5371/25000)⟩, ⟨257, true, (63149/500000)⟩, ⟨79, true, (101181/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [72, 3, 62], ⟨245, true, (59351/200000)⟩⟩, ⟨.polynomial 37, [13], ⟨134, false, (17449/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [55, 74, 84, 7, 54, 50], ⟨56, false, (586539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [55, 9, 83, 28, 79, 21, 60], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 73, 11, 29, 24, 3, 65], ⟨457, true, (34293/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [56, 74, 12, 30, 24, 8, 29], ⟨567, true, (37193/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [3, 0, 81, 86, 91, 19, 27], ⟨237, true, (50951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 69, 10, 79, 81, 72, 23], ⟨368, true, (12369/100000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (12369/100000)⟩, ⟨237, true, (50951/500000)⟩, ⟨567, true, (37193/250000)⟩, ⟨457, true, (34293/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨56, false, (586539/1000000)⟩, ⟨134, false, (17449/20000)⟩, ⟨245, true, (59351/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [51, 4, 77, 78, 29, 23, 12], ⟨367, true, (151359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 43, 72, 26, 94, 9, 93], ⟨27, true, (62907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 44, 73, 27, 52, 50], ⟨457, false, (4429/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [34, 71, 2, 77, 46, 72, 33], ⟨569, true, (120077/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [48, 67, 3, 75, 10, 49], ⟨347, false, (630661/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [49, 68, 4, 76, 48, 70, 1], ⟨579, true, (122549/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [52, 68, 70, 8, 27, 7, 88], ⟨236, true, (101547/1000000)⟩⟩, ⟨.polynomial 40, [5, 95, 21], ⟨25, true, (43139/125000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (43139/125000)⟩, ⟨236, true, (101547/1000000)⟩, ⟨579, true, (122549/1000000)⟩, ⟨347, false, (630661/1000000)⟩, ⟨569, true, (120077/1000000)⟩, ⟨457, false, (4429/12500)⟩, ⟨27, true, (62907/500000)⟩, ⟨367, true, (151359/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [97, 96, 11], ⟨45, true, (71493/200000)⟩⟩, ⟨.polynomial 43, [97, 92, 11], ⟨56, true, (83693/250000)⟩⟩, ⟨.polynomial 45, [88, 87, 14], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 46, [85, 10, 79], ⟨347, true, (337359/1000000)⟩⟩, ⟨.polynomial 47, [84, 12, 76], ⟨358, true, (30969/100000)⟩⟩, ⟨.polynomial 48, [84, 12, 76], ⟨136, true, (337359/1000000)⟩⟩, ⟨.polynomial 49, [85, 24, 18], ⟨139, true, (163169/500000)⟩⟩, ⟨.polynomial 50, [17, 79, 77], ⟨578, true, (83693/250000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (83693/250000)⟩, ⟨139, true, (163169/500000)⟩, ⟨136, true, (337359/1000000)⟩, ⟨358, true, (30969/100000)⟩, ⟨347, true, (337359/1000000)⟩, ⟨129, true, (61593/200000)⟩, ⟨56, true, (83693/250000)⟩, ⟨45, true, (71493/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨578, true, (83693/250000)⟩, ⟨139, true, (163169/500000)⟩, ⟨136, true, (337359/1000000)⟩, ⟨358, true, (30969/100000)⟩, ⟨347, true, (337359/1000000)⟩, ⟨129, true, (61593/200000)⟩, ⟨56, true, (83693/250000)⟩, ⟨45, true, (71493/200000)⟩, ⟨25, true, (43139/125000)⟩, ⟨236, true, (101547/1000000)⟩, ⟨579, true, (122549/1000000)⟩, ⟨347, false, (630661/1000000)⟩, ⟨569, true, (120077/1000000)⟩, ⟨457, false, (4429/12500)⟩, ⟨27, true, (62907/500000)⟩, ⟨179, true, (24393/200000)⟩, ⟨134, false, (17449/20000)⟩, ⟨245, true, (59351/200000)⟩, ⟨24, true, (10021/25000)⟩, ⟨479, true, (184817/1000000)⟩, ⟨38, true, (123943/1000000)⟩, ⟨149, true, (146919/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨146, true, (68427/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨14, true, (32137/100000)⟩, ⟨147, true, (13537/100000)⟩, ⟨359, true, (61821/250000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600931593/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 22, 23, 24, 25, 32, 34, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [77, 71, 8, 20, 42], ⟨28, true, (61219/500000)⟩⟩, ⟨.polynomial 7, [78, 4, 76, 67, 42], ⟨235, true, (140633/1000000)⟩⟩, ⟨.polynomial 60, [62, 23, 61, 55, 35], ⟨145, true, (639/5000)⟩⟩, ⟨.polynomial 10, [20, 52, 66, 56, 35], ⟨259, true, (194617/1000000)⟩⟩, ⟨.polynomial 52, [63, 53, 5, 1, 35], ⟨149, true, (147361/1000000)⟩⟩, ⟨.polynomial 54, [78, 5, 77, 55, 18], ⟨78, true, (161099/1000000)⟩⟩, ⟨.polynomial 16, [5, 9, 77, 72, 42], ⟨38, true, (124091/1000000)⟩⟩, ⟨.polynomial 56, [56, 80, 2, 79, 60, 76, 39], ⟨79, true, (20263/200000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (20263/200000)⟩, ⟨38, true, (124091/1000000)⟩, ⟨78, true, (161099/1000000)⟩, ⟨149, true, (147361/1000000)⟩, ⟨259, true, (194617/1000000)⟩, ⟨145, true, (639/5000)⟩, ⟨235, true, (140633/1000000)⟩, ⟨28, true, (61219/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [18, 7, 69, 79, 4, 2, 47], ⟨257, true, (5061/40000)⟩⟩, ⟨.polynomial 20, [27, 65, 73, 84, 83, 7, 43], ⟨26, true, (215007/1000000)⟩⟩, ⟨.polynomial 23, [59, 68, 5, 66, 63, 12, 42], ⟨369, true, (175581/1000000)⟩⟩, ⟨.polynomial 24, [9, 34, 67, 76, 20, 8, 27], ⟨256, true, (1733/15625)⟩⟩, ⟨.polynomial 58, [36, 27, 71, 73, 34, 31, 49], ⟨379, true, (27869/250000)⟩⟩, ⟨.polynomial 61, [73, 28, 10, 0, 72, 23, 44], ⟨479, true, (36983/200000)⟩⟩, ⟨.polynomial 28, [4, 88, 78], ⟨24, true, (401007/1000000)⟩⟩, ⟨.polynomial 32, [79, 3, 69], ⟨245, true, (18557/62500)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (18557/62500)⟩, ⟨24, true, (401007/1000000)⟩, ⟨479, true, (36983/200000)⟩, ⟨379, true, (27869/250000)⟩, ⟨256, true, (1733/15625)⟩, ⟨369, true, (175581/1000000)⟩, ⟨26, true, (215007/1000000)⟩, ⟨257, true, (5061/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [13], ⟨134, false, (4361/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 81, 91, 7, 61, 57], ⟨56, false, (586531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [62, 9, 90, 32, 86, 23, 67], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 80, 11, 33, 26, 3, 72], ⟨457, true, (21453/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [63, 81, 12, 34, 26, 8, 32], ⟨567, true, (29817/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [3, 0, 88, 93, 98, 19, 30], ⟨237, true, (101907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [60, 76, 10, 86, 88, 79, 25], ⟨368, true, (1237/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [58, 4, 84, 85, 32, 25, 12], ⟨367, true, (15161/100000)⟩⟩]
def state29 : List Endpoint := [⟨367, true, (15161/100000)⟩, ⟨368, true, (1237/10000)⟩, ⟨237, true, (101907/1000000)⟩, ⟨567, true, (29817/200000)⟩, ⟨457, true, (21453/125000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨56, false, (586531/1000000)⟩, ⟨134, false, (4361/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 50, 79, 28, 101, 9, 100], ⟨27, true, (125841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [8, 51, 80, 29, 59, 57], ⟨457, false, (354099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [37, 78, 2, 84, 53, 79, 36], ⟨569, true, (30027/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [55, 74, 3, 82, 10, 56], ⟨347, false, (157623/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [56, 75, 4, 83, 55, 77, 1], ⟨579, true, (61277/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [59, 75, 77, 8, 27, 7, 95], ⟨236, true, (2031/20000)⟩⟩, ⟨.polynomial 40, [5, 102, 21], ⟨25, true, (172683/500000)⟩⟩, ⟨.polynomial 41, [104, 103, 11], ⟨45, true, (44703/125000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (44703/125000)⟩, ⟨25, true, (172683/500000)⟩, ⟨236, true, (2031/20000)⟩, ⟨579, true, (61277/500000)⟩, ⟨347, false, (157623/250000)⟩, ⟨569, true, (30027/250000)⟩, ⟨457, false, (354099/1000000)⟩, ⟨27, true, (125841/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨45, true, (44703/125000)⟩, ⟨25, true, (172683/500000)⟩, ⟨236, true, (2031/20000)⟩, ⟨579, true, (61277/500000)⟩, ⟨347, false, (157623/250000)⟩, ⟨569, true, (30027/250000)⟩, ⟨457, false, (354099/1000000)⟩, ⟨27, true, (125841/1000000)⟩, ⟨367, true, (15161/100000)⟩, ⟨368, true, (1237/10000)⟩, ⟨567, true, (29817/200000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨134, false, (4361/5000)⟩, ⟨245, true, (18557/62500)⟩, ⟨24, true, (401007/1000000)⟩, ⟨479, true, (36983/200000)⟩, ⟨379, true, (27869/250000)⟩, ⟨38, true, (124091/1000000)⟩, ⟨149, true, (147361/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨146, true, (68427/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨14, true, (32137/100000)⟩, ⟨147, true, (13537/100000)⟩, ⟨359, true, (61821/250000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 25, 27, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [68, 63, 10], ⟨56, true, (67017/200000)⟩⟩, ⟨.polynomial 45, [59, 58, 12], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 46, [56, 10, 50], ⟨347, true, (33761/100000)⟩⟩, ⟨.polynomial 47, [55, 12, 47], ⟨358, true, (3097/10000)⟩⟩, ⟨.polynomial 48, [55, 12, 47], ⟨136, true, (33761/100000)⟩⟩, ⟨.polynomial 49, [56, 21, 16], ⟨139, true, (326449/1000000)⟩⟩, ⟨.polynomial 50, [16, 50, 48], ⟨578, true, (67017/200000)⟩⟩, ⟨.polynomial 4, [80, 74, 8, 24, 45], ⟨28, true, (30633/250000)⟩⟩]
def state31 : List Endpoint := [⟨28, true, (30633/250000)⟩, ⟨578, true, (67017/200000)⟩, ⟨139, true, (326449/1000000)⟩, ⟨136, true, (33761/100000)⟩, ⟨358, true, (3097/10000)⟩, ⟨347, true, (33761/100000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨56, true, (67017/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 7, [81, 4, 79, 70, 45], ⟨235, true, (28127/200000)⟩⟩, ⟨.polynomial 60, [65, 27, 64, 58, 39], ⟨145, true, (2559/20000)⟩⟩, ⟨.polynomial 10, [23, 55, 69, 59, 39], ⟨259, true, (24333/125000)⟩⟩, ⟨.polynomial 52, [66, 56, 5, 1, 39], ⟨149, true, (147449/1000000)⟩⟩, ⟨.polynomial 54, [81, 5, 80, 58, 18], ⟨78, true, (80641/500000)⟩⟩, ⟨.polynomial 56, [58, 82, 1, 81, 62, 78, 42], ⟨79, true, (50671/500000)⟩⟩, ⟨.polynomial 57, [17, 6, 71, 81, 3, 1, 49], ⟨257, true, (126589/1000000)⟩⟩, ⟨.polynomial 20, [29, 67, 75, 86, 85, 6, 46], ⟨26, true, (215041/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (215041/1000000)⟩, ⟨257, true, (126589/1000000)⟩, ⟨79, true, (50671/500000)⟩, ⟨78, true, (80641/500000)⟩, ⟨149, true, (147449/1000000)⟩, ⟨259, true, (24333/125000)⟩, ⟨145, true, (2559/20000)⟩, ⟨235, true, (28127/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [61, 70, 4, 68, 65, 11, 45], ⟨369, true, (43921/250000)⟩⟩, ⟨.polynomial 24, [8, 37, 69, 78, 19, 7, 29], ⟨256, true, (55481/500000)⟩⟩, ⟨.polynomial 58, [39, 29, 73, 75, 37, 33, 51], ⟨379, true, (111489/1000000)⟩⟩, ⟨.polynomial 61, [75, 30, 9, 0, 74, 22, 47], ⟨479, true, (46237/250000)⟩⟩, ⟨.polynomial 28, [4, 90, 80], ⟨24, true, (401041/1000000)⟩⟩, ⟨.polynomial 32, [81, 3, 71], ⟨245, true, (148481/500000)⟩⟩, ⟨.polynomial 37, [12], ⟨134, false, (17441/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 83, 93, 7, 63, 59], ⟨56, false, (586529/1000000)⟩⟩]
def state33 : List Endpoint := [⟨56, false, (586529/1000000)⟩, ⟨134, false, (17441/20000)⟩, ⟨245, true, (148481/500000)⟩, ⟨24, true, (401041/1000000)⟩, ⟨479, true, (46237/250000)⟩, ⟨379, true, (111489/1000000)⟩, ⟨256, true, (55481/500000)⟩, ⟨369, true, (43921/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [64, 9, 92, 31, 88, 22, 69], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [64, 82, 11, 32, 25, 3, 74], ⟨457, true, (42917/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [65, 83, 12, 33, 25, 8, 31], ⟨567, true, (74587/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [3, 0, 90, 95, 100, 18, 29], ⟨237, true, (25477/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 78, 10, 88, 90, 81, 24], ⟨368, true, (61851/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [61, 4, 86, 87, 31, 24, 12], ⟨367, true, (151669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [7, 53, 81, 27, 103, 9, 102], ⟨27, true, (125851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [35, 79, 1, 85, 55, 80, 34], ⟨569, true, (30029/250000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (30029/250000)⟩, ⟨27, true, (125851/1000000)⟩, ⟨367, true, (151669/1000000)⟩, ⟨368, true, (61851/500000)⟩, ⟨237, true, (25477/250000)⟩, ⟨567, true, (74587/500000)⟩, ⟨457, true, (42917/250000)⟩, ⟨179, true, (60987/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨569, true, (30029/250000)⟩, ⟨27, true, (125851/1000000)⟩, ⟨367, true, (151669/1000000)⟩, ⟨368, true, (61851/500000)⟩, ⟨237, true, (25477/250000)⟩, ⟨567, true, (74587/500000)⟩, ⟨457, true, (42917/250000)⟩, ⟨179, true, (60987/500000)⟩, ⟨134, false, (17441/20000)⟩, ⟨24, true, (401041/1000000)⟩, ⟨479, true, (46237/250000)⟩, ⟨379, true, (111489/1000000)⟩, ⟨149, true, (147449/1000000)⟩, ⟨235, true, (28127/200000)⟩, ⟨123, true, (10811/100000)⟩, ⟨146, true, (68427/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨14, true, (32137/100000)⟩, ⟨147, true, (13537/100000)⟩, ⟨359, true, (61821/250000)⟩, ⟨136, false, (570799/1000000)⟩, ⟨346, false, (65221/250000)⟩, ⟨578, false, (76869/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 20, 23, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [20, 31, 2, 39, 8, 21], ⟨347, false, (630391/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [21, 32, 3, 40, 20, 34, 1], ⟨579, true, (24511/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [24, 32, 34, 7, 15, 6, 50], ⟨236, true, (101551/1000000)⟩⟩, ⟨.polynomial 41, [58, 57, 9], ⟨45, true, (89417/250000)⟩⟩, ⟨.polynomial 43, [58, 53, 9], ⟨56, true, (167587/500000)⟩⟩, ⟨.polynomial 46, [46, 7, 41], ⟨347, true, (337669/1000000)⟩⟩, ⟨.polynomial 47, [46, 9, 38], ⟨358, true, (154851/500000)⟩⟩, ⟨.polynomial 48, [46, 9, 38], ⟨136, true, (337669/1000000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (337669/1000000)⟩, ⟨358, true, (154851/500000)⟩, ⟨347, true, (337669/1000000)⟩, ⟨56, true, (167587/500000)⟩, ⟨45, true, (89417/250000)⟩, ⟨236, true, (101551/1000000)⟩, ⟨579, true, (24511/200000)⟩, ⟨347, false, (630391/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [47, 19, 15], ⟨139, true, (326463/1000000)⟩⟩, ⟨.polynomial 60, [52, 21, 51, 46, 34], ⟨145, true, (127979/1000000)⟩⟩, ⟨.polynomial 52, [52, 43, 1, 0, 33], ⟨149, true, (29493/200000)⟩⟩, ⟨.polynomial 56, [44, 66, 0, 65, 48, 62, 35], ⟨79, true, (101347/1000000)⟩⟩, ⟨.polynomial 20, [21, 52, 58, 69, 68, 25, 38], ⟨26, true, (215047/1000000)⟩⟩, ⟨.polynomial 23, [46, 54, 2, 53, 50, 5, 37], ⟨369, true, (175707/1000000)⟩⟩, ⟨.polynomial 24, [27, 29, 54, 61, 11, 4, 22], ⟨256, true, (22197/200000)⟩⟩, ⟨.polynomial 58, [31, 22, 57, 59, 29, 25, 43], ⟨379, true, (111493/1000000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (111493/1000000)⟩, ⟨256, true, (22197/200000)⟩, ⟨369, true, (175707/1000000)⟩, ⟨26, true, (215047/1000000)⟩, ⟨79, true, (101347/1000000)⟩, ⟨149, true, (29493/200000)⟩, ⟨145, true, (127979/1000000)⟩, ⟨139, true, (326463/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [3, 72, 62], ⟨24, true, (401047/1000000)⟩⟩, ⟨.polynomial 32, [63, 2, 55], ⟨245, true, (59397/200000)⟩⟩, ⟨.polynomial 63, [57, 2, 25], ⟨139, true, (326467/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨134, false, (872021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [49, 64, 8, 21, 16, 2, 57], ⟨457, true, (171681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [50, 65, 9, 22, 16, 6, 21], ⟨567, true, (37301/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [49, 29, 66, 67, 19, 14, 8], ⟨367, true, (151683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [3, 41, 62, 17, 82, 6, 81], ⟨27, true, (31463/250000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (31463/250000)⟩, ⟨367, true, (151683/1000000)⟩, ⟨567, true, (37301/250000)⟩, ⟨457, true, (171681/1000000)⟩, ⟨134, false, (872021/1000000)⟩, ⟨139, true, (326467/1000000)⟩, ⟨245, true, (59397/200000)⟩, ⟨24, true, (401047/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [23, 60, 1, 65, 43, 61, 22], ⟨569, true, (120121/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [45, 56, 2, 64, 5, 46], ⟨347, false, (630371/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [46, 57, 3, 65, 45, 59, 1], ⟨579, true, (30639/250000)⟩⟩, ⟨.polynomial 41, [82, 81, 6], ⟨45, true, (357681/1000000)⟩⟩, ⟨.polynomial 43, [82, 77, 6], ⟨56, true, (83801/250000)⟩⟩, ⟨.polynomial 46, [70, 6, 65], ⟨347, true, (337683/1000000)⟩⟩, ⟨.polynomial 48, [69, 7, 61], ⟨136, true, (337683/1000000)⟩⟩, ⟨.polynomial 60, [74, 20, 73, 68, 56], ⟨145, true, (25597/200000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (25597/200000)⟩, ⟨136, true, (337683/1000000)⟩, ⟨347, true, (337683/1000000)⟩, ⟨56, true, (83801/250000)⟩, ⟨45, true, (357681/1000000)⟩, ⟨579, true, (30639/250000)⟩, ⟨347, false, (630371/1000000)⟩, ⟨569, true, (120121/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨145, true, (25597/200000)⟩, ⟨136, true, (337683/1000000)⟩, ⟨347, true, (337683/1000000)⟩, ⟨56, true, (83801/250000)⟩, ⟨45, true, (357681/1000000)⟩, ⟨579, true, (30639/250000)⟩, ⟨347, false, (630371/1000000)⟩, ⟨569, true, (120121/1000000)⟩, ⟨27, true, (31463/250000)⟩, ⟨134, false, (872021/1000000)⟩, ⟨139, true, (326467/1000000)⟩, ⟨24, true, (401047/1000000)⟩, ⟨358, true, (154851/500000)⟩, ⟨236, true, (101551/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨235, true, (28127/200000)⟩, ⟨146, true, (68427/500000)⟩, ⟨14, true, (32137/100000)⟩, ⟨147, true, (13537/100000)⟩, ⟨359, true, (61821/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨345, false, (11633871201/25000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (6706523/12550000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 25, 29, 39, 45, 47, 49, 50, 51, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [38, 29, 10, 0, 20], ⟨149, true, (36867/250000)⟩⟩, ⟨.polynomial 56, [30, 52, 0, 51, 34, 48, 22], ⟨79, true, (25337/250000)⟩⟩, ⟨.polynomial 20, [13, 38, 44, 55, 54, 17, 25], ⟨26, true, (215049/1000000)⟩⟩, ⟨.polynomial 23, [32, 40, 2, 39, 36, 4, 24], ⟨369, true, (5491/31250)⟩⟩, ⟨.polynomial 24, [19, 20, 40, 47, 17, 4, 13], ⟨256, true, (110989/1000000)⟩⟩, ⟨.polynomial 28, [2, 57, 47], ⟨24, true, (401049/1000000)⟩⟩, ⟨.polynomial 32, [48, 1, 40], ⟨245, true, (296989/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨134, false, (174403/200000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (174403/200000)⟩, ⟨245, true, (296989/1000000)⟩, ⟨24, true, (401049/1000000)⟩, ⟨256, true, (110989/1000000)⟩, ⟨369, true, (5491/31250)⟩, ⟨26, true, (215049/1000000)⟩, ⟨79, true, (25337/250000)⟩, ⟨149, true, (36867/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [33, 48, 6, 16, 12, 1, 41], ⟨457, true, (42921/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [34, 49, 7, 17, 12, 4, 16], ⟨567, true, (149213/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [34, 24, 50, 51, 23, 11, 6], ⟨367, true, (75843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [3, 29, 46, 13, 66, 5, 65], ⟨27, true, (125853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [4, 30, 47, 14, 35, 33], ⟨457, false, (11063/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [19, 45, 2, 50, 32, 46, 18], ⟨569, true, (60061/500000)⟩⟩, ⟨.polynomial 41, [65, 64, 5], ⟨45, true, (89421/250000)⟩⟩, ⟨.polynomial 43, [65, 60, 5], ⟨56, true, (335213/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (335213/1000000)⟩, ⟨45, true, (89421/250000)⟩, ⟨569, true, (60061/500000)⟩, ⟨457, false, (11063/31250)⟩, ⟨27, true, (125853/1000000)⟩, ⟨367, true, (75843/500000)⟩, ⟨567, true, (149213/1000000)⟩, ⟨457, true, (42921/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [55, 15, 54, 49, 38], ⟨145, true, (63993/500000)⟩⟩, ⟨.polynomial 24, [32, 33, 53, 60, 30, 0, 9], ⟨256, true, (11099/100000)⟩⟩, ⟨.polynomial 64, [3, 44, 68, 49, 69, 46, 5], ⟨68, true, (5713/40000)⟩⟩, ⟨.polynomial 65, [71, 0, 50], ⟨48, true, (13153/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [45, 60, 18, 8, 4, 2, 6], ⟨567, true, (29843/200000)⟩⟩, ⟨.polynomial 50, [0, 49, 47], ⟨578, true, (67043/200000)⟩⟩, ⟨.polynomial 54, [73, 0, 72, 52, 9], ⟨78, true, (80677/500000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (80677/500000)⟩, ⟨578, true, (67043/200000)⟩, ⟨567, true, (29843/200000)⟩, ⟨48, true, (13153/40000)⟩, ⟨68, true, (5713/40000)⟩, ⟨256, true, (11099/100000)⟩, ⟨145, true, (63993/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-13153/40000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-32137/100000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-154851/500000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-68427/500000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-13537/100000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-80677/500000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor21 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-279/1000),[])]
def factor29 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-61821/250000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (13153/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((13153/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (32137/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((32137/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (154851/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((154851/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨146, true, (68427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((68427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (13537/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((13537/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (80677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((80677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (61821/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((61821/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation35.terms (by simpa [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((136059/1000000),(541091/1000000)), ((127767/1000000),(541091/1000000)), ((274789/500000),(405309/500000)), ((274789/500000),(405309/500000)), ((274789/500000),(405309/500000)), ((274789/500000),(863941/1000000)), ((78851/125000),(864439/1000000)), ((151967/500000),(344821/500000)), ((127109/1000000),(1477/3125)), ((295527/1000000),(724657/1000000)), ((423067/500000),1), ((136059/1000000),(28147/62500)), ((127767/1000000),(572927/1000000)), ((727579/1000000),1)]

def box0 : Box := [((31/251),(4441/8000)), ((31/251),(31657/55000)), ((267153/500000),(412571/500000)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313297/500000),(220/251)), ((28167/100000),(740737/1000000)), ((31/251),(241291/500000)), ((6683/25000),(149851/200000)), ((422043/500000),1), ((31/251),(92931/200000)), ((31/251),(31657/55000)), ((28263/40000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(54767/100000)⟩, ⟨1,10,true,(708457/1000000)⟩, ⟨1,11,false,(92931/200000)⟩, ⟨2,0,false,(4441/8000)⟩, ⟨3,2,false,(412571/500000)⟩, ⟨3,10,true,(422043/500000)⟩, ⟨4,3,true,(107069/200000)⟩, ⟨5,13,true,(28263/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(4441/8000)), ((31/251),(31657/55000)), ((26747/50000),(412571/500000)), ((107069/200000),(220/251)), ((26747/50000),(412571/500000)), ((107069/200000),(220/251)), ((125497/200000),(220/251)), ((70867/250000),(739641/1000000)), ((31/251),(241291/500000)), ((284859/1000000),(5929/8000)), ((422043/500000),1), ((31/251),(92931/200000)), ((31/251),(31657/55000)), ((28263/40000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(739641/1000000)⟩, ⟨7,9,false,(5929/8000)⟩, ⟨8,9,true,(284859/1000000)⟩, ⟨9,7,true,(70867/250000)⟩, ⟨10,6,true,(125497/200000)⟩, ⟨11,5,true,(107069/200000)⟩, ⟨12,2,true,(26747/50000)⟩, ⟨12,4,false,(412571/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((132547/1000000),(4441/8000)), ((63273/500000),(31657/55000)), ((26747/50000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(867453/1000000)), ((125497/200000),(220/251)), ((70867/250000),(739641/1000000)), ((31/251),(241291/500000)), ((284859/1000000),(5929/8000)), ((422043/500000),1), ((132547/1000000),(92931/200000)), ((63273/500000),(31657/55000)), ((28263/40000),1)]
def cutGroup2 : List Cut := [⟨13,0,true,(132547/1000000)⟩, ⟨14,11,true,(132547/1000000)⟩, ⟨15,3,false,(867453/1000000)⟩, ⟨16,5,false,(867453/1000000)⟩, ⟨17,12,true,(63273/500000)⟩, ⟨18,1,true,(63273/500000)⟩, ⟨19,3,false,(412571/500000)⟩, ⟨19,4,true,(107069/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((33281/250000),(546083/1000000)), ((63323/500000),(549169/1000000)), ((26747/50000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(867453/1000000)), ((125497/200000),(220/251)), ((70867/250000),(739641/1000000)), ((31/251),(241291/500000)), ((284859/1000000),(5929/8000)), ((422043/500000),1), ((133143/1000000),(456049/1000000)), ((63323/500000),(31657/55000)), ((28263/40000),1)]
def cutGroup3 : List Cut := [⟨20,1,false,(549169/1000000)⟩, ⟨21,0,false,(549169/1000000)⟩, ⟨22,0,true,(33281/250000)⟩, ⟨23,1,true,(63323/500000)⟩, ⟨1,11,false,(456049/1000000)⟩, ⟨2,0,false,(546083/1000000)⟩, ⟨24,12,true,(63323/500000)⟩, ⟨25,11,true,(133143/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33281/250000),(27227/50000)), ((63323/500000),(549169/1000000)), ((26747/50000),(820211/1000000)), ((10869/20000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(866857/1000000)), ((125497/200000),(865607/1000000)), ((70867/250000),(739641/1000000)), ((31/251),(241291/500000)), ((284859/1000000),(5929/8000)), ((168939/200000),1), ((133143/1000000),(456049/1000000)), ((63323/500000),(31657/55000)), ((719369/1000000),1)]
def cutGroup4 : List Cut := [⟨3,2,false,(820211/1000000)⟩, ⟨3,10,true,(168939/200000)⟩, ⟨26,3,true,(108641/200000)⟩, ⟨4,3,true,(10869/20000)⟩, ⟨5,5,false,(866857/1000000)⟩, ⟨5,13,true,(719369/1000000)⟩, ⟨27,6,false,(865607/1000000)⟩, ⟨28,0,false,(27227/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((33281/250000),(27227/50000)), ((63323/500000),(549169/1000000)), ((26747/50000),(820211/1000000)), ((10869/20000),(412571/500000)), ((107069/200000),(412571/500000)), ((107069/200000),(866857/1000000)), ((125497/200000),(865607/1000000)), ((300691/1000000),(21701/31250)), ((126749/1000000),(241291/500000)), ((3681/12500),(3631/5000)), ((168939/200000),1), ((133143/1000000),(456049/1000000)), ((63323/500000),(31657/55000)), ((719369/1000000),1)]
def cutGroup5 : List Cut := [⟨29,8,true,(126749/1000000)⟩, ⟨30,7,false,(352857/500000)⟩, ⟨31,9,false,(735823/1000000)⟩, ⟨6,7,false,(175957/250000)⟩, ⟨7,9,false,(3631/5000)⟩, ⟨8,9,true,(3681/12500)⟩, ⟨32,7,false,(21701/31250)⟩, ⟨9,7,true,(300691/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134089/1000000),(27227/50000)), ((63323/500000),(549169/1000000)), ((107069/200000),(820211/1000000)), ((10869/20000),(412571/500000)), ((107069/200000),(820211/1000000)), ((10869/20000),(865911/1000000)), ((628061/1000000),(865607/1000000)), ((300691/1000000),(21701/31250)), ((126749/1000000),(9507/20000)), ((3681/12500),(3631/5000)), ((168939/200000),1), ((134089/1000000),(456049/1000000)), ((63323/500000),(31657/55000)), ((719369/1000000),1)]
def cutGroup6 : List Cut := [⟨33,8,false,(9507/20000)⟩, ⟨10,6,true,(628061/1000000)⟩, ⟨11,5,true,(10869/20000)⟩, ⟨12,2,true,(107069/200000)⟩, ⟨12,4,false,(820211/1000000)⟩, ⟨13,0,true,(134089/1000000)⟩, ⟨14,11,true,(134089/1000000)⟩, ⟨16,5,false,(865911/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134173/1000000),(27227/50000)), ((63547/500000),(546459/1000000)), ((107069/200000),(820211/1000000)), ((10869/20000),(820211/1000000)), ((10869/20000),(820211/1000000)), ((10869/20000),(865911/1000000)), ((628061/1000000),(865607/1000000)), ((300691/1000000),(21701/31250)), ((126749/1000000),(9507/20000)), ((3681/12500),(3631/5000)), ((168939/200000),1), ((134089/1000000),(28147/62500)), ((3177/25000),(31657/55000)), ((719369/1000000),1)]
def cutGroup7 : List Cut := [⟨17,12,true,(3177/25000)⟩, ⟨18,1,true,(3177/25000)⟩, ⟨19,3,false,(820211/1000000)⟩, ⟨19,4,true,(10869/20000)⟩, ⟨20,1,false,(546459/1000000)⟩, ⟨22,0,true,(134173/1000000)⟩, ⟨23,1,true,(63547/500000)⟩, ⟨1,11,false,(28147/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134173/1000000),(27227/50000)), ((63547/500000),(546459/1000000)), ((107069/200000),(405309/500000)), ((274789/500000),(820211/1000000)), ((10869/20000),(820211/1000000)), ((10869/20000),(27057/31250)), ((628061/1000000),(865607/1000000)), ((300691/1000000),(21701/31250)), ((126749/1000000),(9507/20000)), ((3681/12500),(3631/5000)), ((423067/500000),1), ((4193/31250),(28147/62500)), ((63547/500000),(572927/1000000)), ((719369/1000000),1)]
def cutGroup8 : List Cut := [⟨24,12,true,(63547/500000)⟩, ⟨25,11,true,(4193/31250)⟩, ⟨3,2,false,(405309/500000)⟩, ⟨3,10,true,(423067/500000)⟩, ⟨26,3,true,(544789/1000000)⟩, ⟨34,12,false,(572927/1000000)⟩, ⟨4,3,true,(274789/500000)⟩, ⟨5,5,false,(27057/31250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134173/1000000),(16971/31250)), ((63547/500000),(546459/1000000)), ((107069/200000),(405309/500000)), ((274789/500000),(820211/1000000)), ((10869/20000),(820211/1000000)), ((10869/20000),(27057/31250)), ((628061/1000000),(864439/1000000)), ((151967/500000),(344821/500000)), ((127109/1000000),(9507/20000)), ((295527/1000000),(724657/1000000)), ((423067/500000),1), ((4193/31250),(28147/62500)), ((63547/500000),(572927/1000000)), ((727579/1000000),1)]
def cutGroup9 : List Cut := [⟨5,13,true,(727579/1000000)⟩, ⟨27,6,false,(864439/1000000)⟩, ⟨28,0,false,(16971/31250)⟩, ⟨29,8,true,(127109/1000000)⟩, ⟨7,9,false,(724657/1000000)⟩, ⟨8,9,true,(295527/1000000)⟩, ⟨32,7,false,(344821/500000)⟩, ⟨9,7,true,(151967/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((136059/1000000),(16971/31250)), ((63547/500000),(546459/1000000)), ((10869/20000),(405309/500000)), ((274789/500000),(820211/1000000)), ((10869/20000),(405309/500000)), ((274789/500000),(863941/1000000)), ((78851/125000),(864439/1000000)), ((151967/500000),(344821/500000)), ((127109/1000000),(1477/3125)), ((295527/1000000),(724657/1000000)), ((423067/500000),1), ((136059/1000000),(28147/62500)), ((63547/500000),(572927/1000000)), ((727579/1000000),1)]
def cutGroup10 : List Cut := [⟨33,8,false,(1477/3125)⟩, ⟨10,6,true,(78851/125000)⟩, ⟨11,5,true,(274789/500000)⟩, ⟨12,2,true,(10869/20000)⟩, ⟨12,4,false,(405309/500000)⟩, ⟨13,0,true,(136059/1000000)⟩, ⟨14,11,true,(136059/1000000)⟩, ⟨16,5,false,(863941/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨17,12,true,(127767/1000000)⟩, ⟨18,1,true,(127767/1000000)⟩, ⟨19,3,false,(405309/500000)⟩, ⟨19,4,true,(274789/500000)⟩, ⟨20,1,false,(541091/1000000)⟩, ⟨21,0,false,(541091/1000000)⟩, ⟨35,2,true,(274789/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR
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
  exact coordinate_bounds p hbox hs hstate41


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-74540399251/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-32529243527/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((21791859723/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10688122071/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-43320762431/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-56982599113/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-38469/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((58839074047/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-30985859133/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (5,7,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (392813972371/500000000000)⟩, ⟨145, false, (225211/500000)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨258, false, (814841817151/1000000000000)⟩, ⟨125, false, (773946425907/1000000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨58, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨35, false, (405309/500000)⟩, ⟨34, false, (379787218843/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (85605890337/250000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (58075978811/500000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (57562072953/500000000000)⟩, ⟨35, true, (274789/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (107275990797/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (392813972371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((392813972371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (225211/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((225211/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (318320792279/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((318320792279/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (225211/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((225211/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (417317926153/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((417317926153/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (225211/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((225211/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (142148856419/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((142148856419/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (814841817151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((814841817151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (773946425907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((773946425907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (857128080259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((857128080259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (320207477121/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((320207477121/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (863941/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((863941/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (863941/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((863941/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (674559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((674559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (318340027509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((318340027509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (245611420929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((245611420929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (405309/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((405309/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (379787218843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((379787218843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (139579293269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((139579293269/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (686929633957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((686929633957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (686929633957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((686929633957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (85605890337/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-85605890337/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (58075978811/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-58075978811/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (82682073847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-82682073847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (274789/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-274789/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (179792522879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-179792522879/500000000000))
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (57562072953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-57562072953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (274789/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-274789/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (107275990797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-107275990797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 70, 52], ⟨24, true, (11731/40000)⟩⟩, ⟨.polynomial 1, [70, 67, 35], ⟨45, true, (302151/1000000)⟩⟩, ⟨.polynomial 2, [14, 68, 61], ⟨578, false, (677941/1000000)⟩⟩, ⟨.polynomial 3, [7, 46, 34], ⟨136, false, (162159/250000)⟩⟩, ⟨.polynomial 4, [82, 69, 81, 76, 20], ⟨28, true, (29811/250000)⟩⟩, ⟨.polynomial 5, [74, 70, 73, 71, 19], ⟨78, true, (71063/500000)⟩⟩, ⟨.polynomial 6, [84, 59, 82, 63, 26], ⟨123, true, (26637/250000)⟩⟩, ⟨.polynomial 7, [85, 46, 80, 62, 22], ⟨235, true, (156869/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (156869/1000000)⟩, ⟨123, true, (26637/250000)⟩, ⟨78, true, (71063/500000)⟩, ⟨28, true, (29811/250000)⟩, ⟨136, false, (162159/250000)⟩, ⟨578, false, (677941/1000000)⟩, ⟨45, true, (302151/1000000)⟩, ⟨24, true, (11731/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 50, 63, 52, 10], ⟨234, true, (116943/1000000)⟩⟩, ⟨.polynomial 9, [80, 61, 79, 62, 29], ⟨146, true, (131729/1000000)⟩⟩, ⟨.polynomial 10, [1, 0, 62, 54, 19], ⟨346, true, (11659/125000)⟩⟩, ⟨.polynomial 11, [76, 43, 75, 44, 25], ⟨589, true, (114957/1000000)⟩⟩, ⟨.polynomial 12, [79, 0, 77, 38, 12], ⟨59, true, (95761/1000000)⟩⟩, ⟨.polynomial 13, [67, 39, 62, 45, 14], ⟨259, true, (2637/20000)⟩⟩, ⟨.polynomial 14, [59, 40, 55, 46, 15], ⟨359, true, (171079/1000000)⟩⟩, ⟨.polynomial 15, [56, 39, 55, 42, 18], ⟨156, true, (92087/500000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (92087/500000)⟩, ⟨359, true, (171079/1000000)⟩, ⟨259, true, (2637/20000)⟩, ⟨59, true, (95761/1000000)⟩, ⟨589, true, (114957/1000000)⟩, ⟨346, true, (11659/125000)⟩, ⟨146, true, (131729/1000000)⟩, ⟨234, true, (116943/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 42, 63, 52, 24], ⟨149, true, (28601/200000)⟩⟩, ⟨.polynomial 17, [61, 39, 54, 7, 13], ⟨147, true, (118391/1000000)⟩⟩, ⟨.polynomial 18, [59, 40, 55, 2, 14], ⟨157, true, (105203/1000000)⟩⟩, ⟨.polynomial 19, [14, 58, 84, 74, 26], ⟨38, true, (30009/250000)⟩⟩, ⟨.polynomial 20, [85, 41, 14, 44, 17], ⟨68, true, (114699/1000000)⟩⟩, ⟨.polynomial 21, [19, 67, 87, 71, 90, 7, 39], ⟨457, true, (23753/200000)⟩⟩, ⟨.polynomial 22, [21, 62, 74, 95, 92, 14, 27], ⟨26, true, (41283/200000)⟩⟩, ⟨.polynomial 23, [97, 8, 69, 96, 81, 15, 41], ⟨357, true, (146171/1000000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (146171/1000000)⟩, ⟨26, true, (41283/200000)⟩, ⟨457, true, (23753/200000)⟩, ⟨68, true, (114699/1000000)⟩, ⟨38, true, (30009/250000)⟩, ⟨157, true, (105203/1000000)⟩, ⟨147, true, (118391/1000000)⟩, ⟨149, true, (28601/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 0, 54, 16, 75, 64, 29], ⟨267, true, (4807/40000)⟩⟩, ⟨.polynomial 25, [51, 14, 8, 65, 57, 63, 26], ⟨369, true, (10639/100000)⟩⟩, ⟨.polynomial 26, [18, 16, 66, 79, 82, 62, 30], ⟨256, true, (120513/1000000)⟩⟩, ⟨.polynomial 27, [100, 48, 66, 87, 7, 52, 39], ⟨367, true, (51057/500000)⟩⟩, ⟨.polynomial 28, [73, 50, 64, 0, 69, 58, 32], ⟨567, true, (28139/250000)⟩⟩, ⟨.polynomial 29, [107, 52, 21, 87, 102, 75, 48], ⟨379, true, (108233/1000000)⟩⟩, ⟨.polynomial 30, [7, 100, 82], ⟨24, true, (78483/200000)⟩⟩, ⟨.polynomial 31, [100, 97, 9], ⟨45, true, (60953/200000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (60953/200000)⟩, ⟨24, true, (78483/200000)⟩, ⟨379, true, (108233/1000000)⟩, ⟨567, true, (28139/250000)⟩, ⟨367, true, (51057/500000)⟩, ⟨256, true, (120513/1000000)⟩, ⟨369, true, (10639/100000)⟩, ⟨267, true, (4807/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (60953/200000)⟩, ⟨24, true, (78483/200000)⟩, ⟨379, true, (108233/1000000)⟩, ⟨567, true, (28139/250000)⟩, ⟨367, true, (51057/500000)⟩, ⟨256, true, (120513/1000000)⟩, ⟨369, true, (10639/100000)⟩, ⟨267, true, (4807/40000)⟩, ⟨26, true, (41283/200000)⟩, ⟨68, true, (114699/1000000)⟩, ⟨157, true, (105203/1000000)⟩, ⟨147, true, (118391/1000000)⟩, ⟨359, true, (171079/1000000)⟩, ⟨259, true, (2637/20000)⟩, ⟨59, true, (95761/1000000)⟩, ⟨346, true, (11659/125000)⟩, ⟨234, true, (116943/1000000)⟩, ⟨235, true, (156869/1000000)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨58, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨34, false, (379787218843/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 17, 18, 19, 21, 23, 24, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 58, 60, 61, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 84, 85, 87, 90, 92, 93, 94, 95, 97, 98, 101, 102, 105, 106, 108, 110] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 61, 11], ⟨14, true, (304391/1000000)⟩⟩, ⟨.polynomial 33, [65, 60, 4], ⟨56, true, (74639/250000)⟩⟩, ⟨.polynomial 34, [57, 7, 45], ⟨245, true, (306513/1000000)⟩⟩, ⟨.polynomial 35, [58, 10, 43], ⟨247, true, (12247/40000)⟩⟩, ⟨.polynomial 36, [57, 11, 39], ⟨126, true, (12247/40000)⟩⟩, ⟨.polynomial 37, [20, 52, 48], ⟨345, true, (34909/125000)⟩⟩, ⟨.polynomial 38, [21, 10, 46], ⟨347, true, (144193/500000)⟩⟩, ⟨.polynomial 39, [52, 11, 42], ⟨136, true, (144057/500000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (144057/500000)⟩, ⟨347, true, (144193/500000)⟩, ⟨345, true, (34909/125000)⟩, ⟨126, true, (12247/40000)⟩, ⟨247, true, (12247/40000)⟩, ⟨245, true, (306513/1000000)⟩, ⟨56, true, (74639/250000)⟩, ⟨14, true, (304391/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [9, 35], ⟨28, true, (133659/1000000)⟩⟩, ⟨.polynomial 41, [8, 37], ⟨15, true, (28737/250000)⟩⟩, ⟨.polynomial 42, [6, 34], ⟨257, true, (14313/125000)⟩⟩, ⟨.polynomial 43, [27], ⟨123, true, (116943/1000000)⟩⟩, ⟨.polynomial 44, [62], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 45, [7], ⟨135, false, (90091/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [47, 69, 80, 22, 83, 37], ⟨126, false, (612453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [48, 70, 81, 23, 14, 71], ⟨146, true, (135167/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (135167/1000000)⟩, ⟨126, false, (612453/1000000)⟩, ⟨135, false, (90091/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (116943/1000000)⟩, ⟨257, true, (14313/125000)⟩, ⟨15, true, (28737/250000)⟩, ⟨28, true, (133659/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [49, 71, 82, 24, 30, 29, 57], ⟨569, true, (98633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [49, 6, 81, 85, 77, 69, 54], ⟨179, true, (118181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [49, 69, 76, 86, 85, 35, 30], ⟨357, true, (4493/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 70, 77, 87, 19, 16, 60], ⟨457, true, (163839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 71, 78, 88, 18, 25, 3], ⟨567, true, (135579/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [49, 1, 85, 86, 91, 37, 38], ⟨237, true, (52913/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [50, 2, 86, 87, 52, 43], ⟨347, false, (301733/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [51, 3, 87, 88, 49, 65], ⟨578, false, (119593/200000)⟩⟩]
def state6 : List Endpoint := [⟨578, false, (119593/200000)⟩, ⟨347, false, (301733/500000)⟩, ⟨237, true, (52913/500000)⟩, ⟨567, true, (135579/1000000)⟩, ⟨457, true, (163839/1000000)⟩, ⟨357, true, (4493/20000)⟩, ⟨179, true, (118181/1000000)⟩, ⟨569, true, (98633/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 60, 33, 22, 94, 41, 81], ⟨236, true, (101479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [49, 68, 30, 80, 82, 74, 71], ⟨368, true, (12001/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [49, 10, 21, 81, 42, 76], ⟨346, true, (93741/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [12, 62, 34, 80, 83, 11], ⟨147, true, (125907/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 10, 79, 81, 3, 20, 34], ⟨367, true, (16601/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [50, 72, 76, 2, 7, 25, 18], ⟨267, true, (74499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 2, 75, 23, 100, 31, 99], ⟨27, true, (63181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 3, 76, 24, 19, 87], ⟨127, true, (9497/100000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (9497/100000)⟩, ⟨27, true, (63181/500000)⟩, ⟨267, true, (74499/500000)⟩, ⟨367, true, (16601/125000)⟩, ⟨147, true, (125907/1000000)⟩, ⟨346, true, (93741/1000000)⟩, ⟨368, true, (12001/100000)⟩, ⟨236, true, (101479/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 4, 77, 25, 44, 73, 69], ⟨579, true, (52389/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 73, 4, 6, 81, 77, 43], ⟨156, true, (7477/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [11, 74, 5, 7, 46, 75, 1], ⟨569, true, (53431/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 45, 80, 16, 56, 22], ⟨457, false, (173643/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,4, true⟩, [55, 72, 10, 83, 57, 85], ⟨346, false, (245221/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [56, 73, 11, 84, 23, 55], ⟨136, false, (138639/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 73, 9, 83, 58, 1], ⟨347, false, (595821/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 74, 10, 84, 89, 23], ⟨147, true, (34763/250000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (34763/250000)⟩, ⟨347, false, (595821/1000000)⟩, ⟨136, false, (138639/250000)⟩, ⟨346, false, (245221/1000000)⟩, ⟨457, false, (173643/500000)⟩, ⟨569, true, (53431/500000)⟩, ⟨156, true, (7477/40000)⟩, ⟨579, true, (52389/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨147, true, (34763/250000)⟩, ⟨347, false, (595821/1000000)⟩, ⟨136, false, (138639/250000)⟩, ⟨346, false, (245221/1000000)⟩, ⟨457, false, (173643/500000)⟩, ⟨569, true, (53431/500000)⟩, ⟨156, true, (7477/40000)⟩, ⟨127, true, (9497/100000)⟩, ⟨27, true, (63181/500000)⟩, ⟨267, true, (74499/500000)⟩, ⟨367, true, (16601/125000)⟩, ⟨346, true, (93741/1000000)⟩, ⟨368, true, (12001/100000)⟩, ⟨578, false, (119593/200000)⟩, ⟨237, true, (52913/500000)⟩, ⟨567, true, (135579/1000000)⟩, ⟨457, true, (163839/1000000)⟩, ⟨179, true, (118181/1000000)⟩, ⟨135, false, (90091/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (116943/1000000)⟩, ⟨15, true, (28737/250000)⟩, ⟨28, true, (133659/1000000)⟩, ⟨245, true, (306513/1000000)⟩, ⟨24, true, (78483/200000)⟩, ⟨379, true, (108233/1000000)⟩, ⟨359, true, (171079/1000000)⟩, ⟨235, true, (156869/1000000)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 22, 26, 27, 28, 30, 31, 37, 41, 42, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [2, 43, 10, 52, 54, 6], ⟨157, true, (15439/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [3, 44, 11, 53, 27, 46, 6], ⟨579, true, (54209/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [15, 44, 46, 17, 29, 16, 63], ⟨236, true, (3279/31250)⟩⟩, ⟨.polynomial 46, [63, 35], ⟨249, true, (194111/500000)⟩⟩, ⟨.polynomial 1, [72, 71, 20], ⟨45, true, (349839/1000000)⟩⟩, ⟨.polynomial 47, [73, 69, 5], ⟨14, true, (81263/250000)⟩⟩, ⟨.polynomial 48, [73, 68, 21], ⟨56, true, (321579/1000000)⟩⟩, ⟨.polynomial 49, [66, 16, 55], ⟨247, true, (167499/500000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (167499/500000)⟩, ⟨56, true, (321579/1000000)⟩, ⟨14, true, (81263/250000)⟩, ⟨45, true, (349839/1000000)⟩, ⟨249, true, (194111/500000)⟩, ⟨236, true, (3279/31250)⟩, ⟨579, true, (54209/500000)⟩, ⟨157, true, (15439/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [15, 65, 25], ⟨129, true, (306151/1000000)⟩⟩, ⟨.polynomial 51, [20, 62, 59], ⟨345, true, (279741/1000000)⟩⟩, ⟨.polynomial 52, [63, 22, 54], ⟨358, true, (30601/100000)⟩⟩, ⟨.polynomial 53, [63, 21, 54], ⟨136, true, (39851/125000)⟩⟩, ⟨.polynomial 54, [64, 37, 29], ⟨139, true, (159707/500000)⟩⟩, ⟨.polynomial 55, [28, 57, 55], ⟨578, true, (321579/1000000)⟩⟩, ⟨.polynomial 7, [86, 3, 84, 75, 52], ⟨235, true, (80991/500000)⟩⟩, ⟨.polynomial 8, [35, 70, 76, 71, 43], ⟨234, true, (118461/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (118461/1000000)⟩, ⟨235, true, (80991/500000)⟩, ⟨578, true, (321579/1000000)⟩, ⟨139, true, (159707/500000)⟩, ⟨136, true, (39851/125000)⟩, ⟨358, true, (30601/100000)⟩, ⟨345, true, (279741/1000000)⟩, ⟨129, true, (306151/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [10, 75, 85, 76, 57], ⟨146, true, (34491/250000)⟩⟩, ⟨.polynomial 10, [1, 0, 76, 73, 50], ⟨346, true, (94367/1000000)⟩⟩, ⟨.polynomial 56, [13, 63, 39, 67, 37], ⟨59, true, (70629/500000)⟩⟩, ⟨.polynomial 13, [42, 64, 77, 68, 38], ⟨259, true, (202441/1000000)⟩⟩, ⟨.polynomial 14, [10, 65, 74, 69, 39], ⟨359, true, (252047/1000000)⟩⟩, ⟨.polynomial 57, [41, 21, 81, 73, 51], ⟨127, true, (24203/250000)⟩⟩, ⟨.polynomial 58, [78, 67, 9, 73, 40], ⟨149, true, (162837/1000000)⟩⟩, ⟨.polynomial 17, [79, 66, 75, 6, 25], ⟨147, true, (139521/1000000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (139521/1000000)⟩, ⟨149, true, (162837/1000000)⟩, ⟨127, true, (24203/250000)⟩, ⟨359, true, (252047/1000000)⟩, ⟨259, true, (202441/1000000)⟩, ⟨59, true, (70629/500000)⟩, ⟨346, true, (94367/1000000)⟩, ⟨146, true, (34491/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [92, 10, 91, 70, 28], ⟨78, true, (160829/1000000)⟩⟩, ⟨.polynomial 60, [17, 6, 82, 20, 21, 92, 65], ⟨479, true, (16881/100000)⟩⟩, ⟨.polynomial 61, [71, 94, 3, 93, 75, 90, 45], ⟨79, true, (106019/1000000)⟩⟩, ⟨.polynomial 62, [25, 49, 84, 93, 7, 2, 62], ⟨257, true, (25833/200000)⟩⟩, ⟨.polynomial 22, [52, 81, 87, 98, 97, 13, 59], ⟨26, true, (227941/1000000)⟩⟩, ⟨.polynomial 63, [89, 8, 6, 14, 20, 19, 47], ⟨249, true, (637/1600)⟩⟩, ⟨.polynomial 25, [75, 12, 7, 83, 79, 18, 49], ⟨369, true, (87531/500000)⟩⟩, ⟨.polynomial 26, [16, 14, 84, 91, 28, 82, 61], ⟨256, true, (62447/500000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (62447/500000)⟩, ⟨369, true, (87531/500000)⟩, ⟨249, true, (637/1600)⟩, ⟨26, true, (227941/1000000)⟩, ⟨257, true, (25833/200000)⟩, ⟨79, true, (106019/1000000)⟩, ⟨479, true, (16881/100000)⟩, ⟨78, true, (160829/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [16, 49, 88, 89, 52, 6, 65], ⟨379, true, (22933/200000)⟩⟩, ⟨.polynomial 30, [4, 102, 92], ⟨24, true, (413941/1000000)⟩⟩, ⟨.polynomial 32, [102, 98, 10], ⟨14, true, (325521/1000000)⟩⟩, ⟨.polynomial 34, [94, 3, 85], ⟨245, true, (155447/500000)⟩⟩, ⟨.polynomial 36, [14, 45, 79], ⟨126, true, (33881/100000)⟩⟩, ⟨.polynomial 65, [15, 94, 54], ⟨129, true, (307993/1000000)⟩⟩, ⟨.polynomial 37, [20, 91, 88], ⟨345, true, (280367/1000000)⟩⟩, ⟨.polynomial 38, [21, 49, 87], ⟨347, true, (12807/40000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (12807/40000)⟩, ⟨345, true, (280367/1000000)⟩, ⟨129, true, (307993/1000000)⟩, ⟨126, true, (33881/100000)⟩, ⟨245, true, (155447/500000)⟩, ⟨14, true, (325521/1000000)⟩, ⟨24, true, (413941/1000000)⟩, ⟨379, true, (22933/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (12807/40000)⟩, ⟨345, true, (280367/1000000)⟩, ⟨129, true, (307993/1000000)⟩, ⟨126, true, (33881/100000)⟩, ⟨245, true, (155447/500000)⟩, ⟨14, true, (325521/1000000)⟩, ⟨24, true, (413941/1000000)⟩, ⟨379, true, (22933/200000)⟩, ⟨256, true, (62447/500000)⟩, ⟨369, true, (87531/500000)⟩, ⟨249, true, (637/1600)⟩, ⟨26, true, (227941/1000000)⟩, ⟨257, true, (25833/200000)⟩, ⟨79, true, (106019/1000000)⟩, ⟨147, true, (139521/1000000)⟩, ⟨127, true, (24203/250000)⟩, ⟨359, true, (252047/1000000)⟩, ⟨259, true, (202441/1000000)⟩, ⟨59, true, (70629/500000)⟩, ⟨234, true, (118461/1000000)⟩, ⟨235, true, (80991/500000)⟩, ⟨136, true, (39851/125000)⟩, ⟨358, true, (30601/100000)⟩, ⟨247, true, (167499/500000)⟩, ⟨56, true, (321579/1000000)⟩, ⟨45, true, (349839/1000000)⟩, ⟨236, true, (3279/31250)⟩, ⟨157, true, (15439/125000)⟩, ⟨347, false, (595821/1000000)⟩, ⟨346, false, (245221/1000000)⟩, ⟨27, true, (63181/500000)⟩, ⟨578, false, (119593/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 24, 25, 28, 29, 32, 33, 35, 37, 39, 41, 43, 48, 53, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [6, 41], ⟨28, true, (140991/1000000)⟩⟩, ⟨.polynomial 41, [6, 43], ⟨15, true, (122927/1000000)⟩⟩, ⟨.polynomial 43, [21], ⟨123, true, (118461/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (719633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 68, 78, 15, 9, 69], ⟨146, true, (138027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 69, 79, 16, 23, 22, 59], ⟨569, true, (2287/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [51, 18, 78, 36, 74, 8, 56], ⟨179, true, (61053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [51, 69, 20, 37, 82, 27, 23], ⟨357, true, (15433/62500)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (15433/62500)⟩, ⟨179, true, (61053/500000)⟩, ⟨569, true, (2287/20000)⟩, ⟨146, true, (138027/1000000)⟩, ⟨135, false, (719633/1000000)⟩, ⟨123, true, (118461/1000000)⟩, ⟨15, true, (122927/1000000)⟩, ⟨28, true, (140991/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [52, 70, 21, 38, 33, 12, 62], ⟨457, true, (88579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [53, 71, 22, 39, 33, 17, 3], ⟨567, true, (15087/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [52, 1, 82, 83, 87, 29, 30], ⟨237, true, (21359/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [50, 66, 19, 75, 77, 71, 33], ⟨368, true, (30983/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 7, 15, 76, 31, 73], ⟨346, true, (11797/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 6, 75, 28, 39, 34, 22], ⟨367, true, (151851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [50, 69, 72, 1, 3, 37, 26], ⟨267, true, (158599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 29, 72, 15, 92, 21, 91], ⟨27, true, (128761/1000000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (128761/1000000)⟩, ⟨267, true, (158599/1000000)⟩, ⟨367, true, (151851/1000000)⟩, ⟨346, true, (11797/125000)⟩, ⟨368, true, (30983/250000)⟩, ⟨237, true, (21359/200000)⟩, ⟨567, true, (15087/100000)⟩, ⟨457, true, (88579/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 30, 73, 16, 32, 70, 66], ⟨579, true, (59793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [45, 70, 3, 4, 33, 71, 0], ⟨569, true, (30509/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [14, 45, 75, 10, 54, 50], ⟨457, false, (171329/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [53, 68, 7, 77, 15, 52], ⟨136, false, (553913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 68, 6, 77, 55, 49], ⟨347, false, (595543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 69, 7, 78, 82, 16], ⟨147, true, (69847/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [2, 70, 8, 79, 38, 72, 4], ⟨579, true, (62289/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [54, 70, 72, 13, 43, 12, 89], ⟨236, true, (52937/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (52937/500000)⟩, ⟨579, true, (62289/500000)⟩, ⟨147, true, (69847/500000)⟩, ⟨347, false, (595543/1000000)⟩, ⟨136, false, (553913/1000000)⟩, ⟨457, false, (171329/500000)⟩, ⟨569, true, (30509/250000)⟩, ⟨579, true, (59793/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [97, 96, 15], ⟨45, true, (181579/500000)⟩⟩, ⟨.polynomial 47, [98, 94, 3], ⟨14, true, (162847/500000)⟩⟩, ⟨.polynomial 48, [98, 93, 16], ⟨56, true, (33687/100000)⟩⟩, ⟨.polynomial 49, [91, 12, 80], ⟨247, true, (344599/1000000)⟩⟩, ⟨.polynomial 51, [15, 86, 83], ⟨345, true, (35047/125000)⟩⟩, ⟨.polynomial 52, [87, 17, 78], ⟨358, true, (77483/250000)⟩⟩, ⟨.polynomial 53, [87, 16, 78], ⟨136, true, (337851/1000000)⟩⟩, ⟨.polynomial 54, [88, 38, 24], ⟨139, true, (329771/1000000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (329771/1000000)⟩, ⟨136, true, (337851/1000000)⟩, ⟨358, true, (77483/250000)⟩, ⟨345, true, (35047/125000)⟩, ⟨247, true, (344599/1000000)⟩, ⟨56, true, (33687/100000)⟩, ⟨14, true, (162847/500000)⟩, ⟨45, true, (181579/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨139, true, (329771/1000000)⟩, ⟨136, true, (337851/1000000)⟩, ⟨358, true, (77483/250000)⟩, ⟨345, true, (35047/125000)⟩, ⟨247, true, (344599/1000000)⟩, ⟨56, true, (33687/100000)⟩, ⟨14, true, (162847/500000)⟩, ⟨45, true, (181579/500000)⟩, ⟨236, true, (52937/500000)⟩, ⟨579, true, (62289/500000)⟩, ⟨147, true, (69847/500000)⟩, ⟨347, false, (595543/1000000)⟩, ⟨136, false, (553913/1000000)⟩, ⟨457, false, (171329/500000)⟩, ⟨569, true, (30509/250000)⟩, ⟨27, true, (128761/1000000)⟩, ⟨367, true, (151851/1000000)⟩, ⟨567, true, (15087/100000)⟩, ⟨179, true, (61053/500000)⟩, ⟨135, false, (719633/1000000)⟩, ⟨123, true, (118461/1000000)⟩, ⟨15, true, (122927/1000000)⟩, ⟨28, true, (140991/1000000)⟩, ⟨245, true, (155447/500000)⟩, ⟨24, true, (413941/1000000)⟩, ⟨249, true, (637/1600)⟩, ⟨346, false, (245221/1000000)⟩, ⟨578, false, (119593/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22, 25, 28, 29, 30, 31, 36, 38, 42, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [17, 45, 43], ⟨578, true, (33687/100000)⟩⟩, ⟨.polynomial 7, [74, 3, 72, 63, 40], ⟨235, true, (6509/40000)⟩⟩, ⟨.polynomial 8, [22, 58, 64, 59, 31], ⟨234, true, (118683/1000000)⟩⟩, ⟨.polynomial 9, [9, 63, 73, 64, 45], ⟨146, true, (138051/1000000)⟩⟩, ⟨.polynomial 10, [1, 0, 64, 61, 38], ⟨346, true, (18883/200000)⟩⟩, ⟨.polynomial 56, [12, 51, 26, 55, 33], ⟨59, true, (147731/1000000)⟩⟩, ⟨.polynomial 13, [29, 52, 65, 56, 34], ⟨259, true, (203773/1000000)⟩⟩, ⟨.polynomial 14, [10, 53, 62, 57, 35], ⟨359, true, (3153/12500)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (3153/12500)⟩, ⟨259, true, (203773/1000000)⟩, ⟨59, true, (147731/1000000)⟩, ⟨346, true, (18883/200000)⟩, ⟨146, true, (138051/1000000)⟩, ⟨234, true, (118683/1000000)⟩, ⟨235, true, (6509/40000)⟩, ⟨578, true, (33687/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [28, 18, 69, 61, 39], ⟨127, true, (24289/250000)⟩⟩, ⟨.polynomial 58, [66, 55, 9, 61, 28], ⟨149, true, (33093/200000)⟩⟩, ⟨.polynomial 17, [67, 54, 63, 6, 22], ⟨147, true, (69849/500000)⟩⟩, ⟨.polynomial 59, [80, 10, 79, 58, 24], ⟨78, true, (167151/1000000)⟩⟩, ⟨.polynomial 60, [16, 6, 70, 19, 37, 80, 53], ⟨479, true, (7087/40000)⟩⟩, ⟨.polynomial 61, [59, 82, 3, 81, 63, 78, 41], ⟨79, true, (106817/1000000)⟩⟩, ⟨.polynomial 62, [23, 36, 72, 81, 7, 2, 50], ⟨257, true, (67231/500000)⟩⟩, ⟨.polynomial 22, [39, 69, 75, 86, 85, 13, 47], ⟨26, true, (232539/1000000)⟩⟩]
def state19 : List Endpoint := [⟨26, true, (232539/1000000)⟩, ⟨257, true, (67231/500000)⟩, ⟨79, true, (106817/1000000)⟩, ⟨479, true, (7087/40000)⟩, ⟨78, true, (167151/1000000)⟩, ⟨147, true, (69849/500000)⟩, ⟨149, true, (33093/200000)⟩, ⟨127, true, (24289/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [62, 11, 6, 70, 66, 17, 44], ⟨369, true, (181663/1000000)⟩⟩, ⟨.polynomial 26, [15, 13, 71, 78, 25, 69, 48], ⟨256, true, (125221/1000000)⟩⟩, ⟨.polynomial 64, [15, 36, 75, 76, 38, 5, 52], ⟨379, true, (58347/500000)⟩⟩, ⟨.polynomial 66, [22, 37, 71, 0, 76, 28, 38], ⟨479, true, (194529/1000000)⟩⟩, ⟨.polynomial 30, [4, 90, 80], ⟨24, true, (418539/1000000)⟩⟩, ⟨.polynomial 34, [81, 3, 72], ⟨245, true, (311221/1000000)⟩⟩, ⟨.polynomial 65, [13, 80, 40], ⟨129, true, (156131/500000)⟩⟩, ⟨.polynomial 37, [18, 77, 74], ⟨345, true, (56083/200000)⟩⟩]
def state20 : List Endpoint := [⟨345, true, (56083/200000)⟩, ⟨129, true, (156131/500000)⟩, ⟨245, true, (311221/1000000)⟩, ⟨24, true, (418539/1000000)⟩, ⟨479, true, (194529/1000000)⟩, ⟨379, true, (58347/500000)⟩, ⟨256, true, (125221/1000000)⟩, ⟨369, true, (181663/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [19, 40, 73], ⟨347, true, (169633/500000)⟩⟩, ⟨.polynomial 40, [4, 62], ⟨28, true, (142557/1000000)⟩⟩, ⟨.polynomial 43, [23], ⟨123, true, (118683/1000000)⟩⟩, ⟨.polynomial 45, [3], ⟨135, false, (143917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [69, 13, 96, 43, 92, 5, 74], ⟨179, true, (30671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [69, 87, 15, 44, 36, 7, 79], ⟨457, true, (719/4000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [70, 88, 16, 45, 35, 12, 44], ⟨567, true, (15843/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [69, 1, 99, 100, 104, 28, 29], ⟨237, true, (13367/125000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (13367/125000)⟩, ⟨567, true, (15843/100000)⟩, ⟨457, true, (719/4000)⟩, ⟨179, true, (30671/250000)⟩, ⟨135, false, (143917/200000)⟩, ⟨123, true, (118683/1000000)⟩, ⟨28, true, (142557/1000000)⟩, ⟨347, true, (169633/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 83, 14, 92, 94, 88, 34], ⟨368, true, (62251/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [66, 4, 91, 24, 41, 34, 16], ⟨367, true, (78383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [66, 85, 88, 29, 2, 38, 19], ⟨267, true, (10111/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [66, 24, 88, 10, 67, 63], ⟨457, false, (341529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [47, 85, 2, 31, 28, 86, 45], ⟨569, true, (122873/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [67, 82, 4, 91, 9, 66], ⟨136, false, (110777/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 82, 4, 91, 69, 64], ⟨347, false, (595531/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 83, 5, 92, 96, 35], ⟨147, true, (27941/200000)⟩⟩]
def state22 : List Endpoint := [⟨147, true, (27941/200000)⟩, ⟨347, false, (595531/1000000)⟩, ⟨136, false, (110777/200000)⟩, ⟨569, true, (122873/1000000)⟩, ⟨457, false, (341529/1000000)⟩, ⟨267, true, (10111/62500)⟩, ⟨367, true, (78383/500000)⟩, ⟨368, true, (62251/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨147, true, (27941/200000)⟩, ⟨347, false, (595531/1000000)⟩, ⟨136, false, (110777/200000)⟩, ⟨569, true, (122873/1000000)⟩, ⟨457, false, (341529/1000000)⟩, ⟨267, true, (10111/62500)⟩, ⟨367, true, (78383/500000)⟩, ⟨368, true, (62251/500000)⟩, ⟨237, true, (13367/125000)⟩, ⟨567, true, (15843/100000)⟩, ⟨457, true, (719/4000)⟩, ⟨179, true, (30671/250000)⟩, ⟨135, false, (143917/200000)⟩, ⟨123, true, (118683/1000000)⟩, ⟨28, true, (142557/1000000)⟩, ⟨345, true, (56083/200000)⟩, ⟨245, true, (311221/1000000)⟩, ⟨24, true, (418539/1000000)⟩, ⟨479, true, (194529/1000000)⟩, ⟨379, true, (58347/500000)⟩, ⟨257, true, (67231/500000)⟩, ⟨359, true, (3153/12500)⟩, ⟨235, true, (6509/40000)⟩, ⟨346, false, (245221/1000000)⟩, ⟨578, false, (119593/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨24, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 25, 32, 38, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [2, 41, 6, 50, 21, 43, 3], ⟨579, true, (7797/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [25, 41, 43, 10, 23, 9, 60], ⟨236, true, (106011/1000000)⟩⟩, ⟨.polynomial 1, [68, 67, 12], ⟨45, true, (1463/4000)⟩⟩, ⟨.polynomial 47, [69, 65, 3], ⟨14, true, (65141/200000)⟩⟩, ⟨.polynomial 48, [69, 64, 13], ⟨56, true, (34443/100000)⟩⟩, ⟨.polynomial 49, [62, 10, 51], ⟨247, true, (5434/15625)⟩⟩, ⟨.polynomial 52, [57, 13, 48], ⟨358, true, (155251/500000)⟩⟩, ⟨.polynomial 53, [57, 13, 48], ⟨136, true, (171383/500000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (171383/500000)⟩, ⟨358, true, (155251/500000)⟩, ⟨247, true, (5434/15625)⟩, ⟨56, true, (34443/100000)⟩, ⟨14, true, (65141/200000)⟩, ⟨45, true, (1463/4000)⟩, ⟨236, true, (106011/1000000)⟩, ⟨579, true, (7797/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [58, 27, 19], ⟨139, true, (166189/500000)⟩⟩, ⟨.polynomial 55, [18, 51, 49], ⟨578, true, (34443/100000)⟩⟩, ⟨.polynomial 7, [80, 3, 78, 69, 46], ⟨235, true, (162833/1000000)⟩⟩, ⟨.polynomial 8, [24, 64, 70, 65, 37], ⟨234, true, (23743/200000)⟩⟩, ⟨.polynomial 9, [8, 69, 79, 70, 51], ⟨146, true, (34513/250000)⟩⟩, ⟨.polynomial 10, [1, 0, 70, 67, 44], ⟨346, true, (4721/50000)⟩⟩, ⟨.polynomial 13, [30, 57, 70, 61, 39], ⟨259, true, (6371/31250)⟩⟩, ⟨.polynomial 14, [30, 58, 67, 62, 40], ⟨359, true, (63063/250000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (63063/250000)⟩, ⟨259, true, (6371/31250)⟩, ⟨346, true, (4721/50000)⟩, ⟨146, true, (34513/250000)⟩, ⟨234, true, (23743/200000)⟩, ⟨235, true, (162833/1000000)⟩, ⟨578, true, (34443/100000)⟩, ⟨139, true, (166189/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [29, 16, 74, 66, 44], ⟨127, true, (19439/200000)⟩⟩, ⟨.polynomial 58, [71, 60, 8, 66, 29], ⟨149, true, (6643/40000)⟩⟩, ⟨.polynomial 67, [84, 38, 83, 12, 22], ⟨27, true, (26263/200000)⟩⟩, ⟨.polynomial 59, [85, 9, 84, 63, 23], ⟨78, true, (169763/1000000)⟩⟩, ⟨.polynomial 61, [63, 86, 2, 85, 67, 82, 45], ⟨79, true, (107003/1000000)⟩⟩, ⟨.polynomial 62, [20, 35, 76, 85, 6, 1, 54], ⟨257, true, (16919/125000)⟩⟩, ⟨.polynomial 22, [39, 73, 79, 90, 89, 11, 51], ⟨26, true, (23351/100000)⟩⟩, ⟨.polynomial 25, [66, 9, 5, 74, 70, 15, 48], ⟨369, true, (11459/62500)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (11459/62500)⟩, ⟨26, true, (23351/100000)⟩, ⟨257, true, (16919/125000)⟩, ⟨79, true, (107003/1000000)⟩, ⟨78, true, (169763/1000000)⟩, ⟨27, true, (26263/200000)⟩, ⟨149, true, (6643/40000)⟩, ⟨127, true, (19439/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [13, 11, 75, 82, 22, 73, 52], ⟨256, true, (62633/500000)⟩⟩, ⟨.polynomial 64, [13, 36, 79, 80, 38, 43, 56], ⟨379, true, (29807/250000)⟩⟩, ⟨.polynomial 66, [41, 37, 75, 0, 80, 25, 38], ⟨479, true, (48881/250000)⟩⟩, ⟨.polynomial 30, [4, 94, 84], ⟨24, true, (41951/100000)⟩⟩, ⟨.polynomial 34, [85, 3, 76], ⟨245, true, (155633/500000)⟩⟩, ⟨.polynomial 65, [12, 84, 40], ⟨129, true, (312879/1000000)⟩⟩, ⟨.polynomial 37, [16, 81, 78], ⟨345, true, (14021/50000)⟩⟩, ⟨.polynomial 38, [17, 37, 77], ⟨347, true, (172093/500000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (172093/500000)⟩, ⟨345, true, (14021/50000)⟩, ⟨129, true, (312879/1000000)⟩, ⟨245, true, (155633/500000)⟩, ⟨24, true, (41951/100000)⟩, ⟨479, true, (48881/250000)⟩, ⟨379, true, (29807/250000)⟩, ⟨256, true, (62633/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [4, 66], ⟨28, true, (17861/125000)⟩⟩, ⟨.polynomial 43, [21], ⟨123, true, (23743/200000)⟩⟩, ⟨.polynomial 45, [3], ⟨135, false, (35979/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [73, 13, 100, 16, 96, 5, 78], ⟨179, true, (7673/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 91, 15, 17, 33, 7, 83], ⟨457, true, (180263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 92, 16, 18, 32, 12, 40], ⟨567, true, (40059/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [73, 1, 103, 104, 108, 26, 27], ⟨237, true, (26739/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [71, 87, 14, 96, 98, 92, 32], ⟨368, true, (24917/200000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (24917/200000)⟩, ⟨237, true, (26739/250000)⟩, ⟨567, true, (40059/250000)⟩, ⟨457, true, (180263/1000000)⟩, ⟨179, true, (7673/62500)⟩, ⟨135, false, (35979/50000)⟩, ⟨123, true, (23743/200000)⟩, ⟨28, true, (17861/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨368, true, (24917/200000)⟩, ⟨237, true, (26739/250000)⟩, ⟨567, true, (40059/250000)⟩, ⟨457, true, (180263/1000000)⟩, ⟨179, true, (7673/62500)⟩, ⟨135, false, (35979/50000)⟩, ⟨123, true, (23743/200000)⟩, ⟨28, true, (17861/125000)⟩, ⟨347, true, (172093/500000)⟩, ⟨345, true, (14021/50000)⟩, ⟨245, true, (155633/500000)⟩, ⟨24, true, (41951/100000)⟩, ⟨479, true, (48881/250000)⟩, ⟨379, true, (29807/250000)⟩, ⟨369, true, (11459/62500)⟩, ⟨257, true, (16919/125000)⟩, ⟨127, true, (19439/200000)⟩, ⟨359, true, (63063/250000)⟩, ⟨346, true, (4721/50000)⟩, ⟨146, true, (34513/250000)⟩, ⟨235, true, (162833/1000000)⟩, ⟨136, true, (171383/500000)⟩, ⟨247, true, (5434/15625)⟩, ⟨236, true, (106011/1000000)⟩, ⟨579, true, (7797/62500)⟩, ⟨147, true, (27941/200000)⟩, ⟨347, false, (595531/1000000)⟩, ⟨346, false, (245221/1000000)⟩, ⟨578, false, (119593/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨358, false, (225211/500000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (274789/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 23, 24, 26, 27, 29, 32, 34, 38, 39, 40, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [34, 4, 58, 16, 23, 21, 14], ⟨367, true, (78977/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [34, 52, 55, 19, 2, 23, 16], ⟨267, true, (162631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 27, 55, 10, 8, 63], ⟨127, true, (243/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [35, 28, 56, 11, 36, 32], ⟨457, false, (340677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [30, 53, 3, 22, 21, 54, 28], ⟨569, true, (122903/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [36, 50, 5, 59, 10, 35], ⟨136, false, (276941/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 50, 5, 59, 38, 33], ⟨347, false, (59553/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 51, 6, 60, 64, 26], ⟨147, true, (69853/500000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (69853/500000)⟩, ⟨347, false, (59553/100000)⟩, ⟨136, false, (276941/500000)⟩, ⟨569, true, (122903/1000000)⟩, ⟨457, false, (340677/1000000)⟩, ⟨127, true, (243/2500)⟩, ⟨267, true, (162631/1000000)⟩, ⟨367, true, (78977/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [2, 52, 7, 61, 25, 54, 3], ⟨579, true, (3119/25000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [37, 52, 54, 11, 29, 10, 71], ⟨236, true, (106031/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 13], ⟨45, true, (366263/1000000)⟩⟩, ⟨.polynomial 47, [80, 76, 3], ⟨14, true, (162853/500000)⟩⟩, ⟨.polynomial 48, [80, 75, 14], ⟨56, true, (86559/250000)⟩⟩, ⟨.polynomial 49, [73, 11, 62], ⟨247, true, (348631/1000000)⟩⟩, ⟨.polynomial 50, [11, 72, 18], ⟨129, true, (39121/125000)⟩⟩, ⟨.polynomial 52, [69, 15, 60], ⟨358, true, (62117/200000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (62117/200000)⟩, ⟨129, true, (39121/125000)⟩, ⟨247, true, (348631/1000000)⟩, ⟨56, true, (86559/250000)⟩, ⟨14, true, (162853/500000)⟩, ⟨45, true, (366263/1000000)⟩, ⟨236, true, (106031/1000000)⟩, ⟨579, true, (3119/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [69, 15, 60], ⟨136, true, (171977/500000)⟩⟩, ⟨.polynomial 54, [70, 30, 21], ⟨139, true, (83749/250000)⟩⟩, ⟨.polynomial 55, [20, 63, 61], ⟨578, true, (86559/250000)⟩⟩, ⟨.polynomial 7, [92, 3, 90, 81, 59], ⟨235, true, (162849/1000000)⟩⟩, ⟨.polynomial 8, [26, 76, 82, 77, 50], ⟨234, true, (371/3125)⟩⟩, ⟨.polynomial 10, [0, 40, 81, 78, 56], ⟨346, true, (94421/1000000)⟩⟩, ⟨.polynomial 13, [32, 68, 81, 72, 51], ⟨259, true, (101943/500000)⟩⟩, ⟨.polynomial 14, [32, 69, 78, 73, 52], ⟨359, true, (126127/500000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (126127/500000)⟩, ⟨259, true, (101943/500000)⟩, ⟨346, true, (94421/1000000)⟩, ⟨234, true, (371/3125)⟩, ⟨235, true, (162849/1000000)⟩, ⟨578, true, (86559/250000)⟩, ⟨139, true, (83749/250000)⟩, ⟨136, true, (171977/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [81, 70, 6, 76, 29], ⟨149, true, (83339/500000)⟩⟩, ⟨.polynomial 67, [94, 40, 93, 11, 21], ⟨27, true, (3303/25000)⟩⟩, ⟨.polynomial 59, [95, 7, 94, 73, 22], ⟨78, true, (4267/25000)⟩⟩, ⟨.polynomial 61, [73, 96, 2, 95, 77, 92, 56], ⟨79, true, (53593/500000)⟩⟩, ⟨.polynomial 62, [19, 35, 86, 95, 5, 1, 65], ⟨257, true, (6781/50000)⟩⟩, ⟨.polynomial 22, [40, 83, 89, 100, 99, 9, 62], ⟨26, true, (116857/500000)⟩⟩, ⟨.polynomial 25, [76, 8, 5, 84, 80, 13, 59], ⟨369, true, (11493/62500)⟩⟩, ⟨.polynomial 26, [11, 50, 85, 92, 21, 83, 63], ⟨256, true, (125273/1000000)⟩⟩]
def state31 : List Endpoint := [⟨256, true, (125273/1000000)⟩, ⟨369, true, (11493/62500)⟩, ⟨26, true, (116857/500000)⟩, ⟨257, true, (6781/50000)⟩, ⟨79, true, (53593/500000)⟩, ⟨78, true, (4267/25000)⟩, ⟨27, true, (3303/25000)⟩, ⟨149, true, (83339/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨256, true, (125273/1000000)⟩, ⟨369, true, (11493/62500)⟩, ⟨26, true, (116857/500000)⟩, ⟨257, true, (6781/50000)⟩, ⟨79, true, (53593/500000)⟩, ⟨27, true, (3303/25000)⟩, ⟨359, true, (126127/500000)⟩, ⟨346, true, (94421/1000000)⟩, ⟨234, true, (371/3125)⟩, ⟨235, true, (162849/1000000)⟩, ⟨136, true, (171977/500000)⟩, ⟨358, true, (62117/200000)⟩, ⟨129, true, (39121/125000)⟩, ⟨247, true, (348631/1000000)⟩, ⟨56, true, (86559/250000)⟩, ⟨14, true, (162853/500000)⟩, ⟨45, true, (366263/1000000)⟩, ⟨236, true, (106031/1000000)⟩, ⟨579, true, (3119/25000)⟩, ⟨147, true, (69853/500000)⟩, ⟨347, false, (59553/100000)⟩, ⟨569, true, (122903/1000000)⟩, ⟨127, true, (243/2500)⟩, ⟨367, true, (78977/500000)⟩, ⟨179, true, (7673/62500)⟩, ⟨135, false, (35979/50000)⟩, ⟨123, true, (23743/200000)⟩, ⟨345, true, (14021/50000)⟩, ⟨479, true, (48881/250000)⟩, ⟨578, false, (119593/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (318320792279/500000000000)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨38, false, (245611420929/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (179792522879/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 36, 37, 38, 41, 44, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [8, 24, 56, 57, 26, 28, 35], ⟨379, true, (23877/200000)⟩⟩, ⟨.polynomial 66, [28, 25, 53, 0, 57, 19, 26], ⟨479, true, (195603/1000000)⟩⟩, ⟨.polynomial 30, [4, 71, 61], ⟨24, true, (209857/500000)⟩⟩, ⟨.polynomial 34, [62, 3, 54], ⟨245, true, (311273/1000000)⟩⟩, ⟨.polynomial 37, [11, 58, 55], ⟨345, true, (280421/1000000)⟩⟩, ⟨.polynomial 38, [12, 28, 54], ⟨347, true, (2763/8000)⟩⟩, ⟨.polynomial 40, [3, 44], ⟨28, true, (142957/1000000)⟩⟩, ⟨.polynomial 43, [15], ⟨123, true, (371/3125)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (371/3125)⟩, ⟨28, true, (142957/1000000)⟩, ⟨347, true, (2763/8000)⟩, ⟨345, true, (280421/1000000)⟩, ⟨245, true, (311273/1000000)⟩, ⟨24, true, (209857/500000)⟩, ⟨479, true, (195603/1000000)⟩, ⟨379, true, (23877/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [3], ⟨135, false, (719579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [51, 12, 76, 14, 72, 21, 55], ⟨179, true, (6139/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [51, 67, 14, 15, 26, 6, 60], ⟨457, true, (90211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [52, 68, 15, 16, 25, 11, 32], ⟨567, true, (160559/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [51, 1, 79, 80, 84, 20, 21], ⟨237, true, (106959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [49, 64, 13, 72, 74, 68, 24], ⟨368, true, (124597/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [48, 4, 71, 36, 31, 24, 15], ⟨367, true, (31651/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [48, 66, 69, 22, 2, 28, 18], ⟨267, true, (32573/200000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (32573/200000)⟩, ⟨367, true, (31651/200000)⟩, ⟨368, true, (124597/1000000)⟩, ⟨237, true, (106959/1000000)⟩, ⟨567, true, (160559/1000000)⟩, ⟨457, true, (90211/500000)⟩, ⟨179, true, (6139/50000)⟩, ⟨135, false, (719579/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 35, 69, 10, 8, 76], ⟨127, true, (97201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [49, 36, 70, 11, 50, 47], ⟨457, false, (42559/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [38, 67, 3, 25, 24, 68, 36], ⟨569, true, (24581/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [48, 62, 64, 7, 28, 6, 80], ⟨236, true, (53017/500000)⟩⟩, ⟨.polynomial 1, [88, 87, 9], ⟨45, true, (183211/500000)⟩⟩, ⟨.polynomial 48, [88, 83, 9], ⟨56, true, (346559/1000000)⟩⟩, ⟨.polynomial 49, [81, 6, 71], ⟨247, true, (69773/200000)⟩⟩, ⟨.polynomial 50, [6, 80, 13], ⟨129, true, (312981/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (312981/1000000)⟩, ⟨247, true, (69773/200000)⟩, ⟨56, true, (346559/1000000)⟩, ⟨45, true, (183211/500000)⟩, ⟨236, true, (53017/500000)⟩, ⟨569, true, (24581/200000)⟩, ⟨457, false, (42559/125000)⟩, ⟨127, true, (97201/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [31, 9, 73], ⟨347, true, (86419/250000)⟩⟩, ⟨.polynomial 52, [79, 11, 70], ⟨358, true, (310597/1000000)⟩⟩, ⟨.polynomial 53, [79, 11, 70], ⟨136, true, (68851/200000)⟩⟩, ⟨.polynomial 54, [80, 26, 17], ⟨139, true, (67033/200000)⟩⟩, ⟨.polynomial 55, [16, 73, 71], ⟨578, true, (346559/1000000)⟩⟩, ⟨.polynomial 7, [101, 3, 99, 90, 69], ⟨235, true, (162851/1000000)⟩⟩, ⟨.polynomial 8, [22, 85, 91, 86, 61], ⟨234, true, (118721/1000000)⟩⟩, ⟨.polynomial 13, [27, 77, 89, 81, 61], ⟨259, true, (12743/62500)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (12743/62500)⟩, ⟨234, true, (118721/1000000)⟩, ⟨235, true, (162851/1000000)⟩, ⟨578, true, (346559/1000000)⟩, ⟨139, true, (67033/200000)⟩, ⟨136, true, (68851/200000)⟩, ⟨358, true, (310597/1000000)⟩, ⟨347, true, (86419/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨259, true, (12743/62500)⟩, ⟨234, true, (118721/1000000)⟩, ⟨235, true, (162851/1000000)⟩, ⟨578, true, (346559/1000000)⟩, ⟨139, true, (67033/200000)⟩, ⟨136, true, (68851/200000)⟩, ⟨358, true, (310597/1000000)⟩, ⟨347, true, (86419/250000)⟩, ⟨129, true, (312981/1000000)⟩, ⟨247, true, (69773/200000)⟩, ⟨56, true, (346559/1000000)⟩, ⟨45, true, (183211/500000)⟩, ⟨236, true, (53017/500000)⟩, ⟨569, true, (24581/200000)⟩, ⟨457, false, (42559/125000)⟩, ⟨127, true, (97201/1000000)⟩, ⟨179, true, (6139/50000)⟩, ⟨135, false, (719579/1000000)⟩, ⟨123, true, (371/3125)⟩, ⟨28, true, (142957/1000000)⟩, ⟨345, true, (280421/1000000)⟩, ⟨245, true, (311273/1000000)⟩, ⟨24, true, (209857/500000)⟩, ⟨479, true, (195603/1000000)⟩, ⟨256, true, (125273/1000000)⟩, ⟨257, true, (6781/50000)⟩, ⟨359, true, (126127/500000)⟩, ⟨346, true, (94421/1000000)⟩, ⟨14, true, (162853/500000)⟩, ⟨579, true, (3119/25000)⟩, ⟨147, true, (69853/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨245, false, (320207477121/500000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨48, false, (674559/1000000)⟩, ⟨45, false, (318340027509/500000000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨25, false, (686929633957/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (274789/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 27, 28, 29, 30, 32, 35, 38, 39, 47, 50, 51, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [55, 45, 4, 51, 17], ⟨149, true, (166717/1000000)⟩⟩, ⟨.polynomial 67, [67, 26, 66, 10, 15], ⟨27, true, (132337/1000000)⟩⟩, ⟨.polynomial 59, [68, 5, 67, 48, 16], ⟨78, true, (170871/1000000)⟩⟩, ⟨.polynomial 61, [48, 69, 2, 68, 52, 65, 34], ⟨79, true, (53599/500000)⟩⟩, ⟨.polynomial 62, [33, 23, 60, 68, 4, 1, 41], ⟨257, true, (5427/40000)⟩⟩, ⟨.polynomial 22, [27, 58, 62, 73, 72, 7, 38], ⟨26, true, (233757/1000000)⟩⟩, ⟨.polynomial 25, [51, 33, 5, 59, 55, 11, 37], ⟨369, true, (183991/1000000)⟩⟩, ⟨.polynomial 64, [8, 23, 62, 63, 25, 30, 42], ⟨379, true, (119399/1000000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (119399/1000000)⟩, ⟨369, true, (183991/1000000)⟩, ⟨26, true, (233757/1000000)⟩, ⟨257, true, (5427/40000)⟩, ⟨79, true, (53599/500000)⟩, ⟨78, true, (170871/1000000)⟩, ⟨27, true, (132337/1000000)⟩, ⟨149, true, (166717/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 66, [28, 24, 59, 0, 63, 37, 25], ⟨479, true, (195611/1000000)⟩⟩, ⟨.polynomial 30, [3, 76, 66], ⟨24, true, (419757/1000000)⟩⟩, ⟨.polynomial 40, [0, 48], ⟨28, true, (35743/250000)⟩⟩, ⟨.polynomial 43, [12], ⟨123, true, (118721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [53, 7, 77, 10, 73, 20, 57], ⟨179, true, (61391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 69, 9, 11, 24, 34, 62], ⟨457, true, (180453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 70, 10, 12, 24, 38, 27], ⟨567, true, (80307/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 1, 80, 81, 85, 16, 17], ⟨237, true, (1337/12500)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (1337/12500)⟩, ⟨567, true, (80307/500000)⟩, ⟨457, true, (180453/1000000)⟩, ⟨179, true, (61391/500000)⟩, ⟨123, true, (118721/1000000)⟩, ⟨28, true, (35743/250000)⟩, ⟨24, true, (419757/1000000)⟩, ⟨479, true, (195611/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [52, 66, 40, 73, 75, 70, 22], ⟨368, true, (124599/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [51, 4, 73, 32, 29, 22, 10], ⟨367, true, (39581/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 68, 71, 45, 2, 27, 13], ⟨267, true, (81463/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [51, 49, 71, 26, 52, 50], ⟨457, false, (340419/1000000)⟩⟩, ⟨.polynomial 48, [85, 80, 5], ⟨56, true, (173307/500000)⟩⟩, ⟨.polynomial 49, [78, 2, 69], ⟨247, true, (174463/500000)⟩⟩, ⟨.polynomial 50, [37, 78, 9], ⟨129, true, (312983/1000000)⟩⟩, ⟨.polynomial 68, [50, 5, 71], ⟨347, true, (69149/200000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (69149/200000)⟩, ⟨129, true, (312983/1000000)⟩, ⟨247, true, (174463/500000)⟩, ⟨56, true, (173307/500000)⟩, ⟨457, false, (340419/1000000)⟩, ⟨267, true, (81463/500000)⟩, ⟨367, true, (39581/250000)⟩, ⟨368, true, (124599/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨347, true, (69149/200000)⟩, ⟨129, true, (312983/1000000)⟩, ⟨247, true, (174463/500000)⟩, ⟨56, true, (173307/500000)⟩, ⟨457, false, (340419/1000000)⟩, ⟨367, true, (39581/250000)⟩, ⟨368, true, (124599/1000000)⟩, ⟨237, true, (1337/12500)⟩, ⟨567, true, (80307/500000)⟩, ⟨179, true, (61391/500000)⟩, ⟨123, true, (118721/1000000)⟩, ⟨28, true, (35743/250000)⟩, ⟨479, true, (195611/1000000)⟩, ⟨379, true, (119399/1000000)⟩, ⟨257, true, (5427/40000)⟩, ⟨259, true, (12743/62500)⟩, ⟨234, true, (118721/1000000)⟩, ⟨236, true, (53017/500000)⟩, ⟨569, true, (24581/200000)⟩, ⟨127, true, (97201/1000000)⟩, ⟨135, false, (719579/1000000)⟩, ⟨256, true, (125273/1000000)⟩, ⟨359, true, (126127/500000)⟩, ⟨346, true, (94421/1000000)⟩, ⟨14, true, (162853/500000)⟩, ⟨579, true, (3119/25000)⟩, ⟨147, true, (69853/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨129, false, (142148856419/250000000000)⟩, ⟨124, false, (857128080259/1000000000000)⟩, ⟨89, false, (863941/1000000)⟩, ⟨29, false, (139579293269/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82682073847/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 24, 25, 36, 37, 39, 41, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [45, 6, 36], ⟨358, true, (310599/1000000)⟩⟩, ⟨.polynomial 53, [45, 6, 36], ⟨136, true, (86081/250000)⟩⟩, ⟨.polynomial 54, [46, 15, 11], ⟨139, true, (335181/1000000)⟩⟩, ⟨.polynomial 55, [11, 39, 37], ⟨578, true, (173307/500000)⟩⟩, ⟨.polynomial 58, [50, 41, 1, 47, 24], ⟨149, true, (521/3125)⟩⟩, ⟨.polynomial 67, [62, 19, 61, 7, 9], ⟨27, true, (132389/1000000)⟩⟩, ⟨.polynomial 59, [63, 2, 62, 44, 10], ⟨78, true, (170913/1000000)⟩⟩, ⟨.polynomial 61, [44, 64, 2, 63, 48, 60, 34], ⟨79, true, (107199/1000000)⟩⟩]
def state39 : List Endpoint := [⟨79, true, (107199/1000000)⟩, ⟨78, true, (170913/1000000)⟩, ⟨27, true, (132389/1000000)⟩, ⟨149, true, (521/3125)⟩, ⟨578, true, (173307/500000)⟩, ⟨139, true, (335181/1000000)⟩, ⟨136, true, (86081/250000)⟩, ⟨358, true, (310599/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [33, 19, 55, 63, 23, 1, 40], ⟨257, true, (135687/1000000)⟩⟩, ⟨.polynomial 25, [46, 32, 4, 54, 50, 7, 36], ⟨369, true, (184013/1000000)⟩⟩, ⟨.polynomial 64, [26, 19, 56, 57, 20, 22, 41], ⟨379, true, (597/5000)⟩⟩, ⟨.polynomial 69, [55, 0, 20], ⟨139, true, (167591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [45, 59, 4, 6, 15, 33, 30], ⟨567, true, (160623/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [43, 22, 60, 32, 30, 11, 3], ⟨367, true, (158339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [43, 56, 59, 37, 21, 16, 5], ⟨267, true, (162941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [43, 41, 59, 15, 44, 42], ⟨457, false, (42551/125000)⟩⟩]
def state40 : List Endpoint := [⟨457, false, (42551/125000)⟩, ⟨267, true, (162941/1000000)⟩, ⟨367, true, (158339/1000000)⟩, ⟨567, true, (160623/1000000)⟩, ⟨139, true, (167591/500000)⟩, ⟨379, true, (597/5000)⟩, ⟨369, true, (184013/1000000)⟩, ⟨257, true, (135687/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [72, 67, 3], ⟨56, true, (346623/1000000)⟩⟩, ⟨.polynomial 49, [65, 2, 57], ⟨247, true, (348941/1000000)⟩⟩, ⟨.polynomial 53, [62, 4, 53], ⟨136, true, (344339/1000000)⟩⟩, ⟨.polynomial 58, [65, 56, 7, 62, 39], ⟨149, true, (166721/1000000)⟩⟩, ⟨.polynomial 67, [77, 11, 76, 2, 4], ⟨27, true, (132401/1000000)⟩⟩, ⟨.polynomial 25, [58, 44, 1, 66, 62, 2, 48], ⟨369, true, (92009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [55, 69, 14, 1, 5, 43, 40], ⟨567, true, (10039/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [53, 32, 70, 42, 40, 4, 1], ⟨367, true, (79171/500000)⟩⟩]
def state41 : List Endpoint := [⟨367, true, (79171/500000)⟩, ⟨567, true, (10039/62500)⟩, ⟨369, true, (92009/500000)⟩, ⟨27, true, (132401/1000000)⟩, ⟨149, true, (166721/1000000)⟩, ⟨136, true, (344339/1000000)⟩, ⟨247, true, (348941/1000000)⟩, ⟨56, true, (346623/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨367, true, (79171/500000)⟩, ⟨567, true, (10039/62500)⟩, ⟨358, true, (310599/1000000)⟩, ⟨129, true, (312983/1000000)⟩, ⟨359, true, (126127/500000)⟩, ⟨346, true, (94421/1000000)⟩, ⟨14, true, (162853/500000)⟩, ⟨147, true, (69853/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (417317926153/500000000000)⟩, ⟨345, false, (225211/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 23, 25, 46, 47, 48, 50, 51, 52, 53, 58, 60, 61, 62, 63, 64, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [5, 0, 16], ⟨347, true, (345763/1000000)⟩⟩, ⟨.polynomial 55, [2, 13, 12], ⟨578, true, (5416/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 9, 19, 1, 12, 10], ⟨457, false, (85101/250000)⟩⟩, ⟨.polynomial 59, [32, 1, 31, 17, 0], ⟨78, true, (170923/1000000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (170923/1000000)⟩, ⟨457, false, (85101/250000)⟩, ⟨578, true, (5416/15625)⟩, ⟨347, true, (345763/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-162853/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-312983/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-310599/1000000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-126127/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-69853/500000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-170923/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor27 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (162853/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((162853/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (312983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((312983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (310599/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((310599/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (126127/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((126127/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (69853/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((69853/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (170923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((170923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨16, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((140829/1000000),(529111/1000000)), ((26081/200000),(529111/1000000)), ((56569/100000),(157999/200000)), ((56569/100000),(157999/200000)), ((56569/100000),(157999/200000)), ((578411/1000000),(853987/1000000)), ((163181/250000),(858203/1000000)), ((169203/500000),(664897/1000000)), ((64981/500000),(447091/1000000)), ((12423/40000),(707777/1000000)), ((870323/1000000),1), ((140829/1000000),(436849/1000000)), ((76533/500000),(67909/125000)), ((48527/62500),1)]

def box0 : Box := [((136193/1000000),(107647/200000)), ((127791/1000000),(541091/1000000)), ((274789/500000),(405309/500000)), ((274789/500000),(405309/500000)), ((274789/500000),(405309/500000)), ((556497/1000000),(863941/1000000)), ((78851/125000),(864439/1000000)), ((151967/500000),(344821/500000)), ((127109/1000000),(1477/3125)), ((295527/1000000),(724657/1000000)), ((423067/500000),1), ((68099/500000),(445171/1000000)), ((131191/1000000),(572927/1000000)), ((727579/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(136193/1000000)⟩, ⟨1,1,true,(127791/1000000)⟩, ⟨2,11,false,(445171/1000000)⟩, ⟨3,0,false,(107647/200000)⟩, ⟨4,12,true,(127791/1000000)⟩, ⟨5,11,true,(68099/500000)⟩, ⟨6,5,true,(556497/1000000)⟩, ⟨7,12,true,(131191/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((136193/1000000),(107647/200000)), ((127791/1000000),(541091/1000000)), ((274789/500000),(801589/1000000)), ((3467/6250),(405309/500000)), ((274789/500000),(405309/500000)), ((556497/1000000),(10789/12500)), ((78851/125000),(107763/125000)), ((151967/500000),(344821/500000)), ((25587/200000),(1477/3125)), ((295527/1000000),(724657/1000000)), ((860177/1000000),1), ((68099/500000),(445171/1000000)), ((131191/1000000),(139591/250000)), ((743001/1000000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(801589/1000000)⟩, ⟨8,10,true,(860177/1000000)⟩, ⟨9,3,true,(3467/6250)⟩, ⟨10,12,false,(139591/250000)⟩, ⟨11,5,false,(10789/12500)⟩, ⟨11,13,true,(743001/1000000)⟩, ⟨12,6,false,(107763/125000)⟩, ⟨13,8,true,(25587/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((138023/1000000),(107647/200000)), ((127791/1000000),(541091/1000000)), ((274789/500000),(801589/1000000)), ((3467/6250),(405309/500000)), ((274789/500000),(801589/1000000)), ((556497/1000000),(10789/12500)), ((321289/500000),(107763/125000)), ((155551/500000),(340029/500000)), ((25587/200000),(460471/1000000)), ((76779/250000),(358349/500000)), ((860177/1000000),1), ((68099/500000),(445171/1000000)), ((131191/1000000),(139591/250000)), ((743001/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(358349/500000)⟩, ⟨15,9,true,(76779/250000)⟩, ⟨16,7,false,(340029/500000)⟩, ⟨17,7,true,(155551/500000)⟩, ⟨18,8,false,(460471/1000000)⟩, ⟨19,6,true,(321289/500000)⟩, ⟨20,4,false,(801589/1000000)⟩, ⟨21,0,true,(138023/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((138023/1000000),(267961/500000)), ((25717/200000),(267961/500000)), ((3467/6250),(801589/1000000)), ((3467/6250),(801589/1000000)), ((3467/6250),(801589/1000000)), ((556497/1000000),(861277/1000000)), ((321289/500000),(107763/125000)), ((155551/500000),(340029/500000)), ((25587/200000),(460471/1000000)), ((76779/250000),(358349/500000)), ((860177/1000000),1), ((138023/1000000),(445171/1000000)), ((131191/1000000),(139591/250000)), ((743001/1000000),1)]
def cutGroup3 : List Cut := [⟨22,11,true,(138023/1000000)⟩, ⟨23,5,false,(861277/1000000)⟩, ⟨24,1,true,(25717/200000)⟩, ⟨25,3,false,(801589/1000000)⟩, ⟨25,4,true,(3467/6250)⟩, ⟨26,1,false,(267961/500000)⟩, ⟨27,0,false,(267961/500000)⟩, ⟨28,2,true,(3467/6250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((69093/500000),(535571/1000000)), ((64307/500000),(267961/500000)), ((3467/6250),(397763/500000)), ((3467/6250),(801589/1000000)), ((3467/6250),(801589/1000000)), ((113951/200000),(861277/1000000)), ((321289/500000),(107763/125000)), ((155551/500000),(340029/500000)), ((25587/200000),(460471/1000000)), ((76779/250000),(358349/500000)), ((860177/1000000),1), ((8637/62500),(440707/1000000)), ((18079/125000),(139591/250000)), ((743001/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(69093/500000)⟩, ⟨1,1,true,(64307/500000)⟩, ⟨2,11,false,(440707/1000000)⟩, ⟨3,0,false,(535571/1000000)⟩, ⟨5,11,true,(8637/62500)⟩, ⟨6,5,true,(113951/200000)⟩, ⟨7,12,true,(18079/125000)⟩, ⟨8,2,false,(397763/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((69093/500000),(10679/20000)), ((64307/500000),(267961/500000)), ((3467/6250),(397763/500000)), ((139931/250000),(801589/1000000)), ((3467/6250),(801589/1000000)), ((113951/200000),(858439/1000000)), ((321289/500000),(859813/1000000)), ((155551/500000),(340029/500000)), ((129121/1000000),(460471/1000000)), ((76779/250000),(358349/500000)), ((865319/1000000),1), ((8637/62500),(440707/1000000)), ((18079/125000),(109867/200000)), ((190851/250000),1)]
def cutGroup5 : List Cut := [⟨8,10,true,(865319/1000000)⟩, ⟨9,3,true,(139931/250000)⟩, ⟨10,12,false,(109867/200000)⟩, ⟨11,5,false,(858439/1000000)⟩, ⟨11,13,true,(190851/250000)⟩, ⟨12,6,false,(859813/1000000)⟩, ⟨29,0,false,(10679/20000)⟩, ⟨13,8,true,(129121/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((17431/125000),(10679/20000)), ((64307/500000),(267961/500000)), ((3467/6250),(397763/500000)), ((139931/250000),(801589/1000000)), ((3467/6250),(397763/500000)), ((113951/200000),(858439/1000000)), ((16193/25000),(859813/1000000)), ((65807/200000),(67107/100000)), ((129121/1000000),(28279/62500)), ((309109/1000000),(711393/1000000)), ((865319/1000000),1), ((8637/62500),(440707/1000000)), ((18079/125000),(109867/200000)), ((190851/250000),1)]
def cutGroup6 : List Cut := [⟨14,9,false,(711393/1000000)⟩, ⟨15,9,true,(309109/1000000)⟩, ⟨16,7,false,(67107/100000)⟩, ⟨17,7,true,(65807/200000)⟩, ⟨18,8,false,(28279/62500)⟩, ⟨19,6,true,(16193/25000)⟩, ⟨20,4,false,(397763/500000)⟩, ⟨21,0,true,(17431/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((17431/125000),(106477/200000)), ((25917/200000),(106477/200000)), ((139931/250000),(397763/500000)), ((139931/250000),(397763/500000)), ((139931/250000),(397763/500000)), ((113951/200000),(5357/6250)), ((16193/25000),(859813/1000000)), ((65807/200000),(67107/100000)), ((129121/1000000),(28279/62500)), ((309109/1000000),(711393/1000000)), ((865319/1000000),1), ((17431/125000),(440707/1000000)), ((18079/125000),(109867/200000)), ((190851/250000),1)]
def cutGroup7 : List Cut := [⟨22,11,true,(17431/125000)⟩, ⟨23,5,false,(5357/6250)⟩, ⟨24,1,true,(25917/200000)⟩, ⟨25,3,false,(397763/500000)⟩, ⟨25,4,true,(139931/250000)⟩, ⟨26,1,false,(106477/200000)⟩, ⟨27,0,false,(106477/200000)⟩, ⟨28,2,true,(139931/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((34913/250000),(265707/500000)), ((64811/500000),(106477/200000)), ((139931/250000),(157999/200000)), ((139931/250000),(397763/500000)), ((139931/250000),(397763/500000)), ((578411/1000000),(5357/6250)), ((16193/25000),(859813/1000000)), ((65807/200000),(67107/100000)), ((129121/1000000),(28279/62500)), ((309109/1000000),(711393/1000000)), ((865319/1000000),1), ((139659/1000000),(436849/1000000)), ((76533/500000),(109867/200000)), ((190851/250000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(34913/250000)⟩, ⟨1,1,true,(64811/500000)⟩, ⟨2,11,false,(436849/1000000)⟩, ⟨3,0,false,(265707/500000)⟩, ⟨5,11,true,(139659/1000000)⟩, ⟨6,5,true,(578411/1000000)⟩, ⟨7,12,true,(76533/500000)⟩, ⟨8,2,false,(157999/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((34913/250000),(530147/1000000)), ((64811/500000),(106477/200000)), ((139931/250000),(157999/200000)), ((56569/100000),(397763/500000)), ((139931/250000),(397763/500000)), ((578411/1000000),(213811/250000)), ((16193/25000),(858203/1000000)), ((65807/200000),(67107/100000)), ((64981/500000),(28279/62500)), ((309109/1000000),(711393/1000000)), ((870323/1000000),1), ((139659/1000000),(436849/1000000)), ((76533/500000),(67909/125000)), ((48527/62500),1)]
def cutGroup9 : List Cut := [⟨8,10,true,(870323/1000000)⟩, ⟨9,3,true,(56569/100000)⟩, ⟨10,12,false,(67909/125000)⟩, ⟨11,5,false,(213811/250000)⟩, ⟨11,13,true,(48527/62500)⟩, ⟨12,6,false,(858203/1000000)⟩, ⟨29,0,false,(530147/1000000)⟩, ⟨13,8,true,(64981/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((140829/1000000),(530147/1000000)), ((64811/500000),(106477/200000)), ((139931/250000),(157999/200000)), ((56569/100000),(397763/500000)), ((139931/250000),(157999/200000)), ((578411/1000000),(213811/250000)), ((163181/250000),(858203/1000000)), ((169203/500000),(664897/1000000)), ((64981/500000),(447091/1000000)), ((12423/40000),(707777/1000000)), ((870323/1000000),1), ((139659/1000000),(436849/1000000)), ((76533/500000),(67909/125000)), ((48527/62500),1)]
def cutGroup10 : List Cut := [⟨14,9,false,(707777/1000000)⟩, ⟨15,9,true,(12423/40000)⟩, ⟨16,7,false,(664897/1000000)⟩, ⟨17,7,true,(169203/500000)⟩, ⟨18,8,false,(447091/1000000)⟩, ⟨19,6,true,(163181/250000)⟩, ⟨20,4,false,(157999/200000)⟩, ⟨21,0,true,(140829/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,11,true,(140829/1000000)⟩, ⟨23,5,false,(853987/1000000)⟩, ⟨24,1,true,(26081/200000)⟩, ⟨25,3,false,(157999/200000)⟩, ⟨25,4,true,(56569/100000)⟩, ⟨26,1,false,(529111/1000000)⟩, ⟨27,0,false,(529111/1000000)⟩, ⟨28,2,true,(56569/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmmmp
