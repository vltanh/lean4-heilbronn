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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppmmmp

/-! The scalar contradiction of the HA/RE route Rpmppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmpm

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

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((2230774618143/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((688224184131/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-28574271/393756250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2849525565669/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4053962109999/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-135843/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((13980119566793/1575025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7555388140001/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (1025443479066793/1575025000000000)⟩, ⟨148, false, (189/251)⟩, ⟨369, false, (3867874206043/6275000000000)⟩, ⟨139, false, (660443983521/1004000000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (1025443479066793/1575025000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((1025443479066793/1575025000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (3867874206043/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((3867874206043/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (660443983521/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((660443983521/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (122657589/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((122657589/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52147477439/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52147477439/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5221012227/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5221012227/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (242683201179/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((242683201179/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (83259305228999/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((83259305228999/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (351565562569/1380500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-351565562569/1380500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (1,[256, 14]), (-1,[56, 124]), (-1,[26, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 66, 40], ⟨37, false, (456719/1000000)⟩⟩, ⟨.polynomial 1, [9, 59, 55], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [86, 74, 83, 82, 22], ⟨25, true, (209631/1000000)⟩⟩, ⟨.polynomial 3, [87, 68, 84, 82, 23], ⟨28, true, (109191/1000000)⟩⟩, ⟨.polynomial 4, [84, 71, 82, 78, 18], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [79, 70, 78, 72, 19], ⟨68, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [90, 45, 84, 67, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [0, 55, 85, 56, 30], ⟨389, true, (108141/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (108141/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (68553/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (109191/1000000)⟩, ⟨25, true, (209631/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨37, false, (456719/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 52, 63, 58, 18], ⟨146, true, (3201/20000)⟩⟩, ⟨.polynomial 9, [66, 53, 64, 56, 19], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 10, [86, 64, 80, 68, 8], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 11, [81, 51, 77, 54, 10], ⟨179, true, (113623/1000000)⟩⟩, ⟨.polynomial 12, [87, 42, 77, 49, 27], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [91, 49, 85, 61, 30], ⟨359, true, (161549/1000000)⟩⟩, ⟨.polynomial 14, [80, 6, 79, 54, 34], ⟨789, true, (7143/62500)⟩⟩, ⟨.polynomial 15, [87, 2, 80, 51, 32], ⟨589, true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (55607/500000)⟩, ⟨789, true, (7143/62500)⟩, ⟨359, true, (161549/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨179, true, (113623/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (3201/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 90, 60, 13, 71, 96, 32], ⟨236, true, (14349/100000)⟩⟩, ⟨.polynomial 17, [77, 88, 55, 99, 76, 91, 22], ⟨46, true, (123199/1000000)⟩⟩, ⟨.polynomial 18, [78, 88, 56, 7, 75, 94, 26], ⟨57, true, (140771/1000000)⟩⟩, ⟨.polynomial 19, [5, 8, 91, 81, 97, 75, 41], ⟨279, true, (61099/500000)⟩⟩, ⟨.polynomial 20, [94, 62, 87, 67, 92, 64, 41], ⟨569, true, (30653/200000)⟩⟩, ⟨.polynomial 21, [89, 13, 48, 99, 15, 61, 23], ⟨78, true, (141711/1000000)⟩⟩, ⟨.polynomial 22, [57, 14, 49, 70, 56, 62, 24], ⟨478, true, (48417/500000)⟩⟩, ⟨.polynomial 23, [20, 14, 97, 82, 105, 61, 42], ⟨256, true, (72763/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (72763/500000)⟩, ⟨478, true, (48417/500000)⟩, ⟨78, true, (141711/1000000)⟩, ⟨569, true, (30653/200000)⟩, ⟨279, true, (61099/500000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨236, true, (14349/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 50, 16, 92, 102, 51, 37], ⟨367, true, (1491/15625)⟩⟩, ⟨.polynomial 25, [65, 19, 91, 66, 103, 52, 25], ⟨37, true, (15857/100000)⟩⟩, ⟨.polynomial 26, [86, 54, 64, 78, 85, 5, 31], ⟨469, true, (5429/31250)⟩⟩, ⟨.polynomial 27, [22, 47, 94], ⟨369, false, (56329/100000)⟩⟩, ⟨.polynomial 28, [10, 99, 19], ⟨14, true, (376249/1000000)⟩⟩, ⟨.polynomial 29, [11, 96, 2], ⟨49, true, (389927/1000000)⟩⟩, ⟨.polynomial 30, [106, 8, 7], ⟨48, true, (66309/200000)⟩⟩, ⟨.polynomial 31, [105, 98, 10], ⟨59, true, (67853/200000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (67853/200000)⟩, ⟨48, true, (66309/200000)⟩, ⟨49, true, (389927/1000000)⟩, ⟨14, true, (376249/1000000)⟩, ⟨369, false, (56329/100000)⟩, ⟨469, true, (5429/31250)⟩, ⟨37, true, (15857/100000)⟩, ⟨367, true, (1491/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 10, 63], ⟨58, true, (187741/500000)⟩⟩, ⟨.polynomial 33, [27, 100, 46], ⟨689, false, (646389/1000000)⟩⟩, ⟨.polynomial 34, [17, 89, 78], ⟨123, true, (32949/100000)⟩⟩, ⟨.polynomial 35, [97, 15, 75], ⟨239, true, (154099/500000)⟩⟩, ⟨.polynomial 36, [12, 91, 26], ⟨125, true, (362921/1000000)⟩⟩, ⟨.polynomial 37, [80, 77, 25], ⟨139, true, (299623/1000000)⟩⟩, ⟨.polynomial 38, [13, 78, 64], ⟨369, true, (17589/62500)⟩⟩, ⟨.polynomial 39, [74, 16, 66], ⟨468, true, (141417/500000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (141417/500000)⟩, ⟨369, true, (17589/62500)⟩, ⟨139, true, (299623/1000000)⟩, ⟨125, true, (362921/1000000)⟩, ⟨239, true, (154099/500000)⟩, ⟨123, true, (32949/100000)⟩, ⟨689, false, (646389/1000000)⟩, ⟨58, true, (187741/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (141417/500000)⟩, ⟨369, true, (17589/62500)⟩, ⟨139, true, (299623/1000000)⟩, ⟨125, true, (362921/1000000)⟩, ⟨239, true, (154099/500000)⟩, ⟨123, true, (32949/100000)⟩, ⟨689, false, (646389/1000000)⟩, ⟨58, true, (187741/500000)⟩, ⟨59, true, (67853/200000)⟩, ⟨48, true, (66309/200000)⟩, ⟨49, true, (389927/1000000)⟩, ⟨14, true, (376249/1000000)⟩, ⟨369, false, (56329/100000)⟩, ⟨37, true, (15857/100000)⟩, ⟨367, true, (1491/15625)⟩, ⟨256, true, (72763/500000)⟩, ⟨78, true, (141711/1000000)⟩, ⟨569, true, (30653/200000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨789, true, (7143/62500)⟩, ⟨359, true, (161549/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨389, true, (108141/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (109191/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (660443983521/1004000000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 24, 25, 26, 29, 30, 32, 33, 35, 36, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 69, 72, 73, 76, 77, 78, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 104, 105, 106, 107, 109, 111, 114, 116, 117, 118, 120, 121, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 49], ⟨289, true, (45591/125000)⟩⟩, ⟨.polynomial 41, [71, 31], ⟨279, true, (36431/250000)⟩⟩, ⟨.polynomial 42, [2, 8], ⟨489, true, (104123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [53, 76, 87, 25, 14, 77], ⟨147, true, (15003/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [53, 72, 84, 93, 89, 79, 59], ⟨456, true, (144211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [50, 63, 84, 18, 90, 72, 60], ⟨457, true, (11239/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [51, 64, 85, 19, 15, 71, 3], ⟨478, true, (60949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [52, 65, 86, 20, 17, 71], ⟨479, true, (64747/500000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (64747/500000)⟩, ⟨478, true, (60949/500000)⟩, ⟨457, true, (11239/100000)⟩, ⟨456, true, (144211/1000000)⟩, ⟨147, true, (15003/100000)⟩, ⟨489, true, (104123/1000000)⟩, ⟨279, true, (36431/250000)⟩, ⟨289, true, (45591/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [53, 66, 87, 21, 15, 69, 27], ⟨578, true, (25637/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [53, 2, 25, 93, 92, 4, 62], ⟨567, true, (12561/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [52, 33, 92, 93, 101, 87, 15], ⟨236, true, (152533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 34, 93, 94, 33, 83, 81], ⟨267, true, (30267/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [54, 35, 94, 95, 96, 6, 8], ⟨467, true, (12971/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [53, 30, 93, 96, 52, 32], ⟨689, false, (613807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 34, 93, 30, 105, 90, 18], ⟨237, true, (127793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [52, 77, 87, 0, 104, 41, 98], ⟨67, true, (10281/100000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (10281/100000)⟩, ⟨237, true, (127793/1000000)⟩, ⟨689, false, (613807/1000000)⟩, ⟨467, true, (12971/125000)⟩, ⟨267, true, (30267/250000)⟩, ⟨236, true, (152533/1000000)⟩, ⟨567, true, (12561/100000)⟩, ⟨578, true, (25637/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [53, 78, 88, 1, 104, 102, 24], ⟨79, true, (340483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 79, 89, 2, 86, 19, 71], ⟨179, true, (35373/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [55, 80, 90, 3, 86, 19, 35], ⟨679, true, (126499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [55, 79, 90, 8, 22, 82], ⟨156, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [55, 78, 18, 5, 95, 87, 75], ⟨457, true, (30469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 13, 19, 94, 97, 86, 45], ⟨378, true, (47303/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 3,5, false⟩, [51, 4, 80, 81, 85, 43], ⟨357, true, (97723/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [35, 4, 81, 37, 88, 23, 20], ⟨478, true, (63113/500000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (63113/500000)⟩, ⟨357, true, (97723/1000000)⟩, ⟨378, true, (47303/500000)⟩, ⟨457, true, (30469/250000)⟩, ⟨156, true, (7861/62500)⟩, ⟨679, true, (126499/1000000)⟩, ⟨179, true, (35373/250000)⟩, ⟨79, true, (340483/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (63113/500000)⟩, ⟨357, true, (97723/1000000)⟩, ⟨378, true, (47303/500000)⟩, ⟨457, true, (30469/250000)⟩, ⟨156, true, (7861/62500)⟩, ⟨679, true, (126499/1000000)⟩, ⟨179, true, (35373/250000)⟩, ⟨79, true, (340483/1000000)⟩, ⟨67, true, (10281/100000)⟩, ⟨689, false, (613807/1000000)⟩, ⟨467, true, (12971/125000)⟩, ⟨267, true, (30267/250000)⟩, ⟨236, true, (152533/1000000)⟩, ⟨567, true, (12561/100000)⟩, ⟨578, true, (25637/200000)⟩, ⟨289, true, (45591/125000)⟩, ⟨239, true, (154099/500000)⟩, ⟨59, true, (67853/200000)⟩, ⟨14, true, (376249/1000000)⟩, ⟨369, false, (56329/100000)⟩, ⟨367, true, (1491/15625)⟩, ⟨256, true, (72763/500000)⟩, ⟨78, true, (141711/1000000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨789, true, (7143/62500)⟩, ⟨389, true, (108141/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (109191/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 23, 28, 32, 35, 36, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 100, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,2, false⟩, [9, 25, 5, 51, 80, 29, 79], ⟨27, true, (62259/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 26, 6, 52, 29, 28, 78], ⟨37, true, (20163/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 27, 7, 53, 14, 73, 18], ⟨237, true, (13669/100000)⟩⟩, ⟨.polynomial 43, [11, 23], ⟨39, true, (176271/250000)⟩⟩, ⟨.polynomial 44, [12, 55], ⟨89, true, (35133/50000)⟩⟩, ⟨.polynomial 45, [15, 57], ⟨124, true, (351809/500000)⟩⟩, ⟨.polynomial 46, [5, 82, 76], ⟨24, true, (155259/500000)⟩⟩, ⟨.polynomial 0, [53, 14, 64], ⟨37, false, (98809/250000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (98809/250000)⟩, ⟨24, true, (155259/500000)⟩, ⟨124, true, (351809/500000)⟩, ⟨89, true, (35133/50000)⟩, ⟨39, true, (176271/250000)⟩, ⟨237, true, (13669/100000)⟩, ⟨37, true, (20163/100000)⟩, ⟨27, true, (62259/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [54, 6, 65], ⟨79, false, (534089/1000000)⟩⟩, ⟨.polynomial 47, [85, 31, 9], ⟨48, true, (360937/1000000)⟩⟩, ⟨.polynomial 48, [33, 32, 24], ⟨58, true, (410667/1000000)⟩⟩, ⟨.polynomial 49, [85, 19, 63], ⟨17, true, (28881/100000)⟩⟩, ⟨.polynomial 50, [82, 81, 15], ⟨245, true, (76969/250000)⟩⟩, ⟨.polynomial 51, [34, 81, 17], ⟨125, true, (182151/500000)⟩⟩, ⟨.polynomial 52, [82, 25, 66], ⟨127, true, (76767/250000)⟩⟩, ⟨.polynomial 53, [16, 35, 28], ⟨356, true, (318757/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (318757/1000000)⟩, ⟨127, true, (76767/250000)⟩, ⟨125, true, (182151/500000)⟩, ⟨245, true, (76969/250000)⟩, ⟨17, true, (28881/100000)⟩, ⟨58, true, (410667/1000000)⟩, ⟨48, true, (360937/1000000)⟩, ⟨79, false, (534089/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [74, 73, 22], ⟨139, true, (81873/250000)⟩⟩, ⟨.polynomial 55, [27, 17, 68], ⟨468, true, (161497/500000)⟩⟩, ⟨.polynomial 56, [31, 32, 69], ⟨568, true, (69359/200000)⟩⟩, ⟨.polynomial 3, [101, 14, 98, 46, 65], ⟨28, true, (111577/1000000)⟩⟩, ⟨.polynomial 4, [98, 92, 16, 95, 61], ⟨36, true, (17399/100000)⟩⟩, ⟨.polynomial 57, [29, 16, 93, 43, 12], ⟨68, true, (31987/200000)⟩⟩, ⟨.polynomial 6, [104, 48, 18, 93, 58], ⟨38, true, (100439/1000000)⟩⟩, ⟨.polynomial 7, [0, 85, 19, 86, 72], ⟨389, true, (27597/250000)⟩⟩]
def state10 : List Endpoint := [⟨389, true, (27597/250000)⟩, ⟨38, true, (100439/1000000)⟩, ⟨68, true, (31987/200000)⟩, ⟨36, true, (17399/100000)⟩, ⟨28, true, (111577/1000000)⟩, ⟨568, true, (69359/200000)⟩, ⟨468, true, (161497/500000)⟩, ⟨139, true, (81873/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [17, 80, 42, 11, 59], ⟨45, true, (35183/200000)⟩⟩, ⟨.polynomial 8, [19, 84, 93, 89, 62], ⟨146, true, (32281/200000)⟩⟩, ⟨.polynomial 11, [14, 83, 33, 84, 18], ⟨179, true, (74037/500000)⟩⟩, ⟨.polynomial 12, [17, 51, 22, 82, 69], ⟨489, true, (3761/31250)⟩⟩, ⟨.polynomial 13, [24, 82, 45, 90, 72], ⟨359, true, (181063/1000000)⟩⟩, ⟨.polynomial 14, [36, 5, 24, 86, 75], ⟨789, true, (62103/500000)⟩⟩, ⟨.polynomial 15, [47, 2, 25, 84, 74], ⟨589, true, (15813/125000)⟩⟩, ⟨.polynomial 17, [18, 105, 87, 111, 25, 106, 63], ⟨46, true, (31881/250000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (31881/250000)⟩, ⟨589, true, (15813/125000)⟩, ⟨789, true, (62103/500000)⟩, ⟨359, true, (181063/1000000)⟩, ⟨489, true, (3761/31250)⟩, ⟨179, true, (74037/500000)⟩, ⟨146, true, (32281/200000)⟩, ⟨45, true, (35183/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [19, 20, 88, 31, 18, 108, 67], ⟨57, true, (78823/500000)⟩⟩, ⟨.polynomial 59, [94, 105, 92, 50, 17, 106, 79], ⟨156, true, (33321/250000)⟩⟩, ⟨.polynomial 19, [5, 33, 51, 31, 30, 103, 82], ⟨279, true, (153443/1000000)⟩⟩, ⟨.polynomial 20, [110, 18, 107, 96, 52, 94, 82], ⟨569, true, (16859/100000)⟩⟩, ⟨.polynomial 60, [25, 93, 5, 34, 53, 38, 76], ⟨357, true, (109293/1000000)⟩⟩, ⟨.polynomial 61, [55, 94, 25, 99, 113, 20, 83], ⟨147, true, (83863/500000)⟩⟩, ⟨.polynomial 21, [46, 14, 89, 34, 16, 95, 57], ⟨78, true, (162963/1000000)⟩⟩, ⟨.polynomial 62, [8, 115, 34, 42, 56, 39, 81], ⟨479, true, (31997/200000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (31997/200000)⟩, ⟨78, true, (162963/1000000)⟩, ⟨147, true, (83863/500000)⟩, ⟨357, true, (109293/1000000)⟩, ⟨569, true, (16859/100000)⟩, ⟨279, true, (153443/1000000)⟩, ⟨156, true, (33321/250000)⟩, ⟨57, true, (78823/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨479, true, (31997/200000)⟩, ⟨78, true, (162963/1000000)⟩, ⟨147, true, (83863/500000)⟩, ⟨357, true, (109293/1000000)⟩, ⟨569, true, (16859/100000)⟩, ⟨279, true, (153443/1000000)⟩, ⟨156, true, (33321/250000)⟩, ⟨57, true, (78823/500000)⟩, ⟨46, true, (31881/250000)⟩, ⟨589, true, (15813/125000)⟩, ⟨789, true, (62103/500000)⟩, ⟨179, true, (74037/500000)⟩, ⟨146, true, (32281/200000)⟩, ⟨45, true, (35183/200000)⟩, ⟨389, true, (27597/250000)⟩, ⟨38, true, (100439/1000000)⟩, ⟨36, true, (17399/100000)⟩, ⟨28, true, (111577/1000000)⟩, ⟨568, true, (69359/200000)⟩, ⟨468, true, (161497/500000)⟩, ⟨127, true, (76767/250000)⟩, ⟨245, true, (76969/250000)⟩, ⟨24, true, (155259/500000)⟩, ⟨124, true, (351809/500000)⟩, ⟨39, true, (176271/250000)⟩, ⟨237, true, (13669/100000)⟩, ⟨37, true, (20163/100000)⟩, ⟨27, true, (62259/500000)⟩, ⟨478, true, (63113/500000)⟩, ⟨457, true, (30469/250000)⟩, ⟨679, true, (126499/1000000)⟩, ⟨79, true, (340483/1000000)⟩, ⟨67, true, (10281/100000)⟩, ⟨689, false, (613807/1000000)⟩, ⟨289, true, (45591/125000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27, 33, 34, 36, 37, 38, 39, 40, 43, 45, 47, 48, 49, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 122] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [17, 4, 34, 80, 82, 18, 45], ⟨256, true, (3411/20000)⟩⟩, ⟨.polynomial 24, [16, 31, 15, 33, 25, 57, 46], ⟨367, true, (6391/62500)⟩⟩, ⟨.polynomial 27, [18, 53, 79], ⟨369, false, (561729/1000000)⟩⟩, ⟨.polynomial 28, [11, 82, 15], ⟨14, true, (381929/1000000)⟩⟩, ⟨.polynomial 30, [85, 5, 32], ⟨48, true, (382189/1000000)⟩⟩, ⟨.polynomial 31, [85, 82, 9], ⟨59, true, (35459/100000)⟩⟩, ⟨.polynomial 64, [31, 80, 9], ⟨235, true, (338983/1000000)⟩⟩, ⟨.polynomial 35, [32, 12, 69], ⟨239, true, (383133/1000000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (383133/1000000)⟩, ⟨235, true, (338983/1000000)⟩, ⟨59, true, (35459/100000)⟩, ⟨48, true, (382189/1000000)⟩, ⟨14, true, (381929/1000000)⟩, ⟨369, false, (561729/1000000)⟩, ⟨367, true, (6391/62500)⟩, ⟨256, true, (3411/20000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [7, 81, 14], ⟨125, true, (198417/500000)⟩⟩, ⟨.polynomial 37, [72, 71, 20], ⟨139, true, (167037/500000)⟩⟩, ⟨.polynomial 38, [8, 72, 40], ⟨369, true, (64351/200000)⟩⟩, ⟨.polynomial 41, [31, 47], ⟨279, true, (32077/200000)⟩⟩, ⟨.polynomial 42, [31, 45], ⟨489, true, (25839/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [68, 84, 90, 96, 26, 34, 72], ⟨456, true, (150059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [65, 76, 45, 40, 98, 56, 50], ⟨127, false, (533807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [66, 77, 46, 41, 10, 83, 2], ⟨478, true, (134259/1000000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (134259/1000000)⟩, ⟨127, false, (533807/1000000)⟩, ⟨456, true, (150059/1000000)⟩, ⟨489, true, (25839/200000)⟩, ⟨279, true, (32077/200000)⟩, ⟨369, true, (64351/200000)⟩, ⟨139, true, (167037/500000)⟩, ⟨125, true, (198417/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [66, 0, 17, 97, 96, 2, 34], ⟨567, true, (68347/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 23, 96, 97, 39, 38, 40], ⟨246, true, (182087/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 24, 97, 98, 45, 92, 38], ⟨267, true, (129529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 25, 98, 99, 100, 48, 21], ⟨467, true, (53799/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [66, 24, 97, 100, 105, 13, 12], ⟨236, true, (5267/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [67, 25, 98, 101, 66, 30], ⟨689, false, (611653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [67, 32, 53, 23, 107, 98, 14], ⟨237, true, (146943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 26, 97, 0, 106, 39, 103], ⟨67, true, (51501/500000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (51501/500000)⟩, ⟨237, true, (146943/1000000)⟩, ⟨689, false, (611653/1000000)⟩, ⟨236, true, (5267/31250)⟩, ⟨467, true, (53799/500000)⟩, ⟨267, true, (129529/1000000)⟩, ⟨246, true, (182087/500000)⟩, ⟨567, true, (68347/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [67, 27, 98, 1, 106, 48, 18], ⟨79, true, (2771/8000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 28, 99, 2, 97, 15, 83], ⟨179, true, (149771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [69, 29, 100, 3, 97, 15, 30], ⟨679, true, (34001/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [68, 89, 15, 4, 48, 97, 86], ⟨457, true, (31509/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [68, 40, 101, 10, 67, 63], ⟨468, false, (20499/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 29, 17, 104, 105, 97, 43], ⟨378, true, (23711/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [15, 87, 11, 103, 51, 91, 2], ⟨456, true, (156067/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [28, 4, 93, 29, 99, 50, 18], ⟨478, true, (68833/500000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (68833/500000)⟩, ⟨456, true, (156067/1000000)⟩, ⟨378, true, (23711/250000)⟩, ⟨468, false, (20499/31250)⟩, ⟨457, true, (31509/250000)⟩, ⟨679, true, (34001/250000)⟩, ⟨179, true, (149771/1000000)⟩, ⟨79, true, (2771/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨478, true, (68833/500000)⟩, ⟨456, true, (156067/1000000)⟩, ⟨378, true, (23711/250000)⟩, ⟨468, false, (20499/31250)⟩, ⟨457, true, (31509/250000)⟩, ⟨679, true, (34001/250000)⟩, ⟨179, true, (149771/1000000)⟩, ⟨79, true, (2771/8000)⟩, ⟨67, true, (51501/500000)⟩, ⟨689, false, (611653/1000000)⟩, ⟨236, true, (5267/31250)⟩, ⟨467, true, (53799/500000)⟩, ⟨267, true, (129529/1000000)⟩, ⟨246, true, (182087/500000)⟩, ⟨567, true, (68347/500000)⟩, ⟨125, true, (198417/500000)⟩, ⟨239, true, (383133/1000000)⟩, ⟨59, true, (35459/100000)⟩, ⟨14, true, (381929/1000000)⟩, ⟨369, false, (561729/1000000)⟩, ⟨367, true, (6391/62500)⟩, ⟨78, true, (162963/1000000)⟩, ⟨357, true, (109293/1000000)⟩, ⟨57, true, (78823/500000)⟩, ⟨589, true, (15813/125000)⟩, ⟨789, true, (62103/500000)⟩, ⟨389, true, (27597/250000)⟩, ⟨38, true, (100439/1000000)⟩, ⟨36, true, (17399/100000)⟩, ⟨28, true, (111577/1000000)⟩, ⟨568, true, (69359/200000)⟩, ⟨24, true, (155259/500000)⟩, ⟨39, true, (176271/250000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 23, 24, 26, 28, 29, 30, 33, 35, 39, 41, 42, 46, 47, 48, 49, 50, 54, 56, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [19, 5, 56, 20, 59, 30, 24], ⟨578, true, (141117/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 51, 1, 12, 32, 78, 30], ⟨27, true, (25377/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 27, 7, 52, 30, 29, 34], ⟨37, true, (207309/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 28, 8, 53, 13, 73, 19], ⟨237, true, (76227/500000)⟩⟩, ⟨.polynomial 43, [12, 24], ⟨39, true, (178027/250000)⟩⟩, ⟨.polynomial 44, [13, 55], ⟨89, true, (175713/250000)⟩⟩, ⟨.polynomial 45, [17, 57], ⟨124, true, (88431/125000)⟩⟩, ⟨.polynomial 46, [5, 82, 76], ⟨24, true, (62577/200000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (62577/200000)⟩, ⟨124, true, (88431/125000)⟩, ⟨89, true, (175713/250000)⟩, ⟨39, true, (178027/250000)⟩, ⟨237, true, (76227/500000)⟩, ⟨37, true, (207309/1000000)⟩, ⟨27, true, (25377/200000)⟩, ⟨578, true, (141117/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [54, 15, 64], ⟨37, false, (12167/31250)⟩⟩, ⟨.polynomial 0, [55, 6, 65], ⟨79, false, (52841/100000)⟩⟩, ⟨.polynomial 47, [85, 31, 10], ⟨48, true, (393629/1000000)⟩⟩, ⟨.polynomial 48, [34, 32, 10], ⟨58, true, (230863/500000)⟩⟩, ⟨.polynomial 49, [85, 20, 63], ⟨17, true, (144501/500000)⟩⟩, ⟨.polynomial 65, [23, 80, 71], ⟨123, true, (22159/62500)⟩⟩, ⟨.polynomial 50, [83, 82, 18], ⟨245, true, (78009/250000)⟩⟩, ⟨.polynomial 52, [82, 27, 66], ⟨127, true, (315529/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (315529/1000000)⟩, ⟨245, true, (78009/250000)⟩, ⟨123, true, (22159/62500)⟩, ⟨17, true, (144501/500000)⟩, ⟨58, true, (230863/500000)⟩, ⟨48, true, (393629/1000000)⟩, ⟨79, false, (52841/100000)⟩, ⟨37, false, (12167/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [38, 36, 30], ⟨356, true, (348243/1000000)⟩⟩, ⟨.polynomial 54, [74, 73, 23], ⟨139, true, (335771/1000000)⟩⟩, ⟨.polynomial 55, [29, 18, 68], ⟨468, true, (42283/125000)⟩⟩, ⟨.polynomial 56, [33, 18, 69], ⟨568, true, (370811/1000000)⟩⟩, ⟨.polynomial 66, [17, 91, 15, 28, 10], ⟨36, true, (2739/15625)⟩⟩, ⟨.polynomial 57, [29, 15, 92, 42, 11], ⟨68, true, (165687/1000000)⟩⟩, ⟨.polynomial 6, [101, 48, 17, 92, 58], ⟨38, true, (6349/62500)⟩⟩, ⟨.polynomial 7, [0, 84, 18, 85, 72], ⟨389, true, (27883/250000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (27883/250000)⟩, ⟨38, true, (6349/62500)⟩, ⟨68, true, (165687/1000000)⟩, ⟨36, true, (2739/15625)⟩, ⟨568, true, (370811/1000000)⟩, ⟨468, true, (42283/125000)⟩, ⟨139, true, (335771/1000000)⟩, ⟨356, true, (348243/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [10, 86, 94, 87, 63], ⟨138, true, (14027/125000)⟩⟩, ⟨.polynomial 58, [17, 80, 43, 10, 60], ⟨45, true, (22507/125000)⟩⟩, ⟨.polynomial 8, [19, 84, 93, 89, 63], ⟨146, true, (32389/200000)⟩⟩, ⟨.polynomial 11, [14, 83, 34, 84, 18], ⟨179, true, (18971/125000)⟩⟩, ⟨.polynomial 12, [17, 52, 22, 82, 70], ⟨489, true, (32847/250000)⟩⟩, ⟨.polynomial 13, [24, 82, 46, 90, 73], ⟨359, true, (186491/1000000)⟩⟩, ⟨.polynomial 14, [37, 6, 24, 86, 76], ⟨789, true, (125491/1000000)⟩⟩, ⟨.polynomial 15, [48, 2, 25, 84, 75], ⟨589, true, (26677/200000)⟩⟩]
def state20 : List Endpoint := [⟨589, true, (26677/200000)⟩, ⟨789, true, (125491/1000000)⟩, ⟨359, true, (186491/1000000)⟩, ⟨489, true, (32847/250000)⟩, ⟨179, true, (18971/125000)⟩, ⟨146, true, (32389/200000)⟩, ⟨45, true, (22507/125000)⟩, ⟨138, true, (14027/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [17, 105, 87, 109, 25, 106, 66], ⟨46, true, (64211/500000)⟩⟩, ⟨.polynomial 18, [18, 20, 88, 31, 48, 108, 68], ⟨57, true, (162871/1000000)⟩⟩, ⟨.polynomial 59, [94, 105, 92, 51, 17, 106, 80], ⟨156, true, (138313/1000000)⟩⟩, ⟨.polynomial 68, [9, 100, 88, 112, 52, 48, 79], ⟨256, true, (184107/1000000)⟩⟩, ⟨.polynomial 19, [6, 34, 53, 32, 31, 104, 84], ⟨279, true, (164231/1000000)⟩⟩, ⟨.polynomial 20, [111, 19, 108, 97, 54, 95, 84], ⟨569, true, (42979/250000)⟩⟩, ⟨.polynomial 60, [26, 94, 6, 35, 55, 40, 78], ⟨357, true, (118909/1000000)⟩⟩, ⟨.polynomial 61, [57, 95, 26, 100, 114, 21, 85], ⟨147, true, (169351/1000000)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (169351/1000000)⟩, ⟨357, true, (118909/1000000)⟩, ⟨569, true, (42979/250000)⟩, ⟨279, true, (164231/1000000)⟩, ⟨256, true, (184107/1000000)⟩, ⟨156, true, (138313/1000000)⟩, ⟨57, true, (162871/1000000)⟩, ⟨46, true, (64211/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨147, true, (169351/1000000)⟩, ⟨357, true, (118909/1000000)⟩, ⟨569, true, (42979/250000)⟩, ⟨279, true, (164231/1000000)⟩, ⟨256, true, (184107/1000000)⟩, ⟨156, true, (138313/1000000)⟩, ⟨57, true, (162871/1000000)⟩, ⟨46, true, (64211/500000)⟩, ⟨589, true, (26677/200000)⟩, ⟨789, true, (125491/1000000)⟩, ⟨179, true, (18971/125000)⟩, ⟨146, true, (32389/200000)⟩, ⟨138, true, (14027/125000)⟩, ⟨389, true, (27883/250000)⟩, ⟨38, true, (6349/62500)⟩, ⟨68, true, (165687/1000000)⟩, ⟨36, true, (2739/15625)⟩, ⟨568, true, (370811/1000000)⟩, ⟨468, true, (42283/125000)⟩, ⟨127, true, (315529/1000000)⟩, ⟨245, true, (78009/250000)⟩, ⟨89, true, (175713/250000)⟩, ⟨39, true, (178027/250000)⟩, ⟨237, true, (76227/500000)⟩, ⟨37, true, (207309/1000000)⟩, ⟨27, true, (25377/200000)⟩, ⟨478, true, (68833/500000)⟩, ⟨456, true, (156067/1000000)⟩, ⟨457, true, (31509/250000)⟩, ⟨679, true, (34001/250000)⟩, ⟨79, true, (2771/8000)⟩, ⟨67, true, (51501/500000)⟩, ⟨689, false, (611653/1000000)⟩, ⟨59, true, (35459/100000)⟩, ⟨369, false, (561729/1000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 34, 35, 36, 37, 38, 40, 41, 44, 45, 47, 48, 49, 57, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [31, 13, 52, 22, 15, 57, 34], ⟨78, true, (165779/1000000)⟩⟩, ⟨.polynomial 62, [9, 77, 22, 29, 34, 27, 45], ⟨479, true, (170913/1000000)⟩⟩, ⟨.polynomial 24, [16, 31, 15, 33, 24, 54, 44], ⟨367, true, (104427/1000000)⟩⟩, ⟨.polynomial 27, [19, 51, 75], ⟨369, false, (560423/1000000)⟩⟩, ⟨.polynomial 28, [11, 78, 15], ⟨14, true, (383367/1000000)⟩⟩, ⟨.polynomial 30, [81, 4, 31], ⟨48, true, (79289/200000)⟩⟩, ⟨.polynomial 31, [81, 78, 8], ⟨59, true, (89479/250000)⟩⟩, ⟨.polynomial 64, [30, 76, 8], ⟨235, true, (364363/1000000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (364363/1000000)⟩, ⟨59, true, (89479/250000)⟩, ⟨48, true, (79289/200000)⟩, ⟨14, true, (383367/1000000)⟩, ⟨369, false, (560423/1000000)⟩, ⟨367, true, (104427/1000000)⟩, ⟨479, true, (170913/1000000)⟩, ⟨78, true, (165779/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [31, 11, 65], ⟨239, true, (81937/200000)⟩⟩, ⟨.polynomial 36, [13, 77, 14], ⟨125, true, (20771/50000)⟩⟩, ⟨.polynomial 37, [68, 67, 20], ⟨139, true, (42221/125000)⟩⟩, ⟨.polynomial 38, [8, 68, 40], ⟨369, true, (333431/1000000)⟩⟩, ⟨.polynomial 41, [31, 47], ⟨279, true, (41201/250000)⟩⟩, ⟨.polynomial 42, [31, 45], ⟨489, true, (27203/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [62, 71, 44, 38, 93, 53, 49], ⟨127, false, (532633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [63, 72, 45, 39, 9, 78, 1], ⟨478, true, (137813/1000000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (137813/1000000)⟩, ⟨127, false, (532633/1000000)⟩, ⟨489, true, (27203/200000)⟩, ⟨279, true, (41201/250000)⟩, ⟨369, true, (333431/1000000)⟩, ⟨139, true, (42221/125000)⟩, ⟨125, true, (20771/50000)⟩, ⟨239, true, (81937/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [63, 0, 15, 92, 91, 43, 33], ⟨567, true, (35299/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 22, 91, 92, 42, 86, 36], ⟨267, true, (65729/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [61, 20, 90, 93, 98, 10, 9], ⟨236, true, (87931/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [62, 21, 91, 94, 95, 47, 17], ⟨467, true, (108633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [63, 22, 92, 95, 62, 28], ⟨689, false, (610683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 30, 51, 20, 101, 92, 12], ⟨237, true, (152897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 23, 91, 0, 100, 38, 97], ⟨67, true, (25791/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [63, 24, 92, 1, 100, 45, 16], ⟨79, true, (87129/250000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (87129/250000)⟩, ⟨67, true, (25791/250000)⟩, ⟨237, true, (152897/1000000)⟩, ⟨689, false, (610683/1000000)⟩, ⟨467, true, (108633/1000000)⟩, ⟨236, true, (87931/500000)⟩, ⟨267, true, (65729/500000)⟩, ⟨567, true, (35299/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [64, 25, 93, 2, 91, 13, 78], ⟨179, true, (152603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [65, 26, 94, 3, 91, 13, 27], ⟨679, true, (138719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [64, 83, 13, 4, 46, 91, 81], ⟨457, true, (126729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 27, 46, 97, 98, 90, 39], ⟨378, true, (47519/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [13, 81, 10, 96, 48, 84, 1], ⟨456, true, (78493/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [25, 3, 86, 26, 109, 107, 106], ⟨27, true, (63829/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [26, 4, 87, 27, 93, 48, 16], ⟨478, true, (28343/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [27, 5, 88, 28, 91, 48, 39], ⟨578, true, (73313/500000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (73313/500000)⟩, ⟨478, true, (28343/200000)⟩, ⟨27, true, (63829/500000)⟩, ⟨456, true, (78493/500000)⟩, ⟨378, true, (47519/500000)⟩, ⟨457, true, (126729/1000000)⟩, ⟨679, true, (138719/1000000)⟩, ⟨179, true, (152603/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨578, true, (73313/500000)⟩, ⟨478, true, (28343/200000)⟩, ⟨27, true, (63829/500000)⟩, ⟨456, true, (78493/500000)⟩, ⟨378, true, (47519/500000)⟩, ⟨457, true, (126729/1000000)⟩, ⟨679, true, (138719/1000000)⟩, ⟨179, true, (152603/1000000)⟩, ⟨79, true, (87129/250000)⟩, ⟨67, true, (25791/250000)⟩, ⟨689, false, (610683/1000000)⟩, ⟨467, true, (108633/1000000)⟩, ⟨236, true, (87931/500000)⟩, ⟨267, true, (65729/500000)⟩, ⟨567, true, (35299/250000)⟩, ⟨489, true, (27203/200000)⟩, ⟨279, true, (41201/250000)⟩, ⟨125, true, (20771/50000)⟩, ⟨239, true, (81937/200000)⟩, ⟨59, true, (89479/250000)⟩, ⟨14, true, (383367/1000000)⟩, ⟨369, false, (560423/1000000)⟩, ⟨367, true, (104427/1000000)⟩, ⟨78, true, (165779/1000000)⟩, ⟨357, true, (118909/1000000)⟩, ⟨57, true, (162871/1000000)⟩, ⟨789, true, (125491/1000000)⟩, ⟨389, true, (27883/250000)⟩, ⟨38, true, (6349/62500)⟩, ⟨36, true, (2739/15625)⟩, ⟨39, true, (178027/250000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 22, 23, 25, 27, 28, 29, 31, 33, 38, 41, 45, 46, 48, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 26, 6, 48, 29, 28, 30], ⟨37, true, (209707/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 27, 7, 49, 13, 68, 19], ⟨237, true, (31651/200000)⟩⟩, ⟨.polynomial 43, [11, 24], ⟨39, true, (714441/1000000)⟩⟩, ⟨.polynomial 44, [12, 51], ⟨89, true, (351507/500000)⟩⟩, ⟨.polynomial 45, [15, 53], ⟨124, true, (708483/1000000)⟩⟩, ⟨.polynomial 0, [49, 13, 58], ⟨37, false, (387203/1000000)⟩⟩, ⟨.polynomial 0, [50, 5, 59], ⟨79, false, (131503/250000)⟩⟩, ⟨.polynomial 48, [32, 30, 7], ⟨58, true, (118819/250000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (118819/250000)⟩, ⟨79, false, (131503/250000)⟩, ⟨37, false, (387203/1000000)⟩, ⟨124, true, (708483/1000000)⟩, ⟨89, true, (351507/500000)⟩, ⟨39, true, (714441/1000000)⟩, ⟨237, true, (31651/200000)⟩, ⟨37, true, (209707/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [78, 17, 57], ⟨17, true, (72291/250000)⟩⟩, ⟨.polynomial 65, [21, 73, 64], ⟨123, true, (180931/500000)⟩⟩, ⟨.polynomial 69, [8, 26, 63], ⟨239, true, (416059/1000000)⟩⟩, ⟨.polynomial 50, [77, 76, 16], ⟨245, true, (312729/1000000)⟩⟩, ⟨.polynomial 52, [76, 25, 61], ⟨127, true, (158729/500000)⟩⟩, ⟨.polynomial 53, [37, 35, 27], ⟨356, true, (91133/250000)⟩⟩, ⟨.polynomial 54, [68, 67, 21], ⟨139, true, (338603/1000000)⟩⟩, ⟨.polynomial 55, [26, 16, 63], ⟨468, true, (85837/250000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (85837/250000)⟩, ⟨139, true, (338603/1000000)⟩, ⟨356, true, (91133/250000)⟩, ⟨127, true, (158729/500000)⟩, ⟨245, true, (312729/1000000)⟩, ⟨239, true, (416059/1000000)⟩, ⟨123, true, (180931/500000)⟩, ⟨17, true, (72291/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [30, 16, 64], ⟨568, true, (190411/500000)⟩⟩, ⟨.polynomial 66, [16, 85, 14, 26, 10], ⟨36, true, (44299/250000)⟩⟩, ⟨.polynomial 57, [27, 14, 86, 41, 11], ⟨68, true, (41797/250000)⟩⟩, ⟨.polynomial 6, [95, 46, 16, 86, 53], ⟨38, true, (51007/500000)⟩⟩, ⟨.polynomial 7, [0, 78, 17, 79, 67], ⟨389, true, (13991/125000)⟩⟩, ⟨.polynomial 67, [11, 80, 88, 81, 58], ⟨138, true, (3539/31250)⟩⟩, ⟨.polynomial 8, [17, 77, 86, 82, 57], ⟨146, true, (16209/100000)⟩⟩, ⟨.polynomial 11, [14, 76, 31, 77, 17], ⟨179, true, (3829/25000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (3829/25000)⟩, ⟨146, true, (16209/100000)⟩, ⟨138, true, (3539/31250)⟩, ⟨389, true, (13991/125000)⟩, ⟨38, true, (51007/500000)⟩, ⟨68, true, (41797/250000)⟩, ⟨36, true, (44299/250000)⟩, ⟨568, true, (190411/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [21, 75, 43, 82, 66], ⟨359, true, (187759/1000000)⟩⟩, ⟨.polynomial 14, [33, 4, 21, 78, 69], ⟨789, true, (31491/250000)⟩⟩, ⟨.polynomial 15, [45, 41, 22, 77, 68], ⟨589, true, (16987/125000)⟩⟩, ⟨.polynomial 17, [15, 97, 79, 101, 22, 98, 59], ⟨46, true, (16077/125000)⟩⟩, ⟨.polynomial 18, [16, 19, 80, 30, 45, 100, 61], ⟨57, true, (82619/500000)⟩⟩, ⟨.polynomial 59, [86, 97, 84, 48, 15, 98, 73], ⟨156, true, (70257/500000)⟩⟩, ⟨.polynomial 19, [5, 32, 49, 28, 27, 95, 76], ⟨279, true, (6711/40000)⟩⟩, ⟨.polynomial 20, [102, 16, 99, 88, 50, 86, 76], ⟨569, true, (10799/62500)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (10799/62500)⟩, ⟨279, true, (6711/40000)⟩, ⟨156, true, (70257/500000)⟩, ⟨57, true, (82619/500000)⟩, ⟨46, true, (16077/125000)⟩, ⟨589, true, (16987/125000)⟩, ⟨789, true, (31491/250000)⟩, ⟨359, true, (187759/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [24, 85, 5, 31, 51, 36, 70], ⟨357, true, (121751/1000000)⟩⟩, ⟨.polynomial 61, [53, 86, 24, 91, 105, 18, 77], ⟨147, true, (4247/25000)⟩⟩, ⟨.polynomial 21, [43, 13, 82, 31, 15, 87, 55], ⟨78, true, (83453/500000)⟩⟩, ⟨.polynomial 62, [8, 107, 31, 40, 54, 36, 75], ⟨479, true, (86967/500000)⟩⟩, ⟨.polynomial 70, [112, 4, 25, 107, 109, 22, 80], ⟨256, true, (37761/200000)⟩⟩, ⟨.polynomial 24, [17, 43, 16, 46, 34, 85, 75], ⟨367, true, (26281/250000)⟩⟩, ⟨.polynomial 71, [20, 108, 93], ⟨13, true, (90799/250000)⟩⟩, ⟨.polynomial 27, [21, 83, 107], ⟨369, false, (558523/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, false, (558523/1000000)⟩, ⟨13, true, (90799/250000)⟩, ⟨367, true, (26281/250000)⟩, ⟨256, true, (37761/200000)⟩, ⟨479, true, (86967/500000)⟩, ⟨78, true, (83453/500000)⟩, ⟨147, true, (4247/25000)⟩, ⟨357, true, (121751/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨369, false, (558523/1000000)⟩, ⟨13, true, (90799/250000)⟩, ⟨367, true, (26281/250000)⟩, ⟨256, true, (37761/200000)⟩, ⟨479, true, (86967/500000)⟩, ⟨78, true, (83453/500000)⟩, ⟨147, true, (4247/25000)⟩, ⟨357, true, (121751/1000000)⟩, ⟨569, true, (10799/62500)⟩, ⟨279, true, (6711/40000)⟩, ⟨156, true, (70257/500000)⟩, ⟨57, true, (82619/500000)⟩, ⟨46, true, (16077/125000)⟩, ⟨589, true, (16987/125000)⟩, ⟨789, true, (31491/250000)⟩, ⟨179, true, (3829/25000)⟩, ⟨146, true, (16209/100000)⟩, ⟨138, true, (3539/31250)⟩, ⟨389, true, (13991/125000)⟩, ⟨38, true, (51007/500000)⟩, ⟨36, true, (44299/250000)⟩, ⟨568, true, (190411/500000)⟩, ⟨468, true, (85837/250000)⟩, ⟨127, true, (158729/500000)⟩, ⟨245, true, (312729/1000000)⟩, ⟨39, true, (714441/1000000)⟩, ⟨237, true, (31651/200000)⟩, ⟨37, true, (209707/1000000)⟩, ⟨478, true, (28343/200000)⟩, ⟨27, true, (63829/500000)⟩, ⟨456, true, (78493/500000)⟩, ⟨457, true, (126729/1000000)⟩, ⟨679, true, (138719/1000000)⟩, ⟨79, true, (87129/250000)⟩, ⟨689, false, (610683/1000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 37, 38, 39, 41, 42, 43, 45, 46, 48, 50, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [12, 73, 16], ⟨14, true, (191853/500000)⟩⟩, ⟨.polynomial 31, [75, 72, 9], ⟨59, true, (5606/15625)⟩⟩, ⟨.polynomial 64, [28, 70, 9], ⟨235, true, (186503/500000)⟩⟩, ⟨.polynomial 35, [29, 12, 59], ⟨239, true, (41903/100000)⟩⟩, ⟨.polynomial 36, [7, 71, 14], ⟨125, true, (422319/1000000)⟩⟩, ⟨.polynomial 37, [62, 61, 20], ⟨139, true, (8479/25000)⟩⟩, ⟨.polynomial 38, [8, 62, 38], ⟨369, true, (336843/1000000)⟩⟩, ⟨.polynomial 42, [29, 41], ⟨489, true, (27677/200000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (27677/200000)⟩, ⟨369, true, (336843/1000000)⟩, ⟨139, true, (8479/25000)⟩, ⟨125, true, (422319/1000000)⟩, ⟨239, true, (41903/100000)⟩, ⟨235, true, (186503/500000)⟩, ⟨59, true, (5606/15625)⟩, ⟨14, true, (191853/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [55, 64, 41, 35, 86, 47, 43], ⟨127, false, (266069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [55, 37, 14, 84, 83, 39, 30], ⟨567, true, (142731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [54, 20, 83, 84, 39, 78, 33], ⟨267, true, (132007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [53, 19, 82, 85, 90, 8, 7], ⟨236, true, (178397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [54, 20, 83, 86, 87, 43, 16], ⟨467, true, (109157/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [55, 21, 84, 87, 54, 26], ⟨689, false, (610329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [54, 21, 82, 40, 91, 34, 88], ⟨67, true, (51699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [55, 22, 83, 41, 91, 40, 13], ⟨79, true, (87387/250000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (87387/250000)⟩, ⟨67, true, (51699/500000)⟩, ⟨689, false, (610329/1000000)⟩, ⟨467, true, (109157/1000000)⟩, ⟨236, true, (178397/1000000)⟩, ⟨267, true, (132007/1000000)⟩, ⟨567, true, (142731/1000000)⟩, ⟨127, false, (266069/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 23, 84, 42, 82, 10, 69], ⟨179, true, (153477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 24, 85, 43, 82, 10, 25], ⟨679, true, (34971/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [56, 74, 27, 44, 42, 82, 72], ⟨457, true, (25387/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 25, 42, 88, 89, 81, 36], ⟨378, true, (23787/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [11, 72, 9, 87, 44, 75, 1], ⟨456, true, (6287/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [21, 3, 77, 23, 100, 98, 97], ⟨27, true, (16001/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [22, 4, 78, 24, 84, 44, 14], ⟨478, true, (143227/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [23, 5, 79, 25, 82, 44, 36], ⟨578, true, (148999/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (148999/1000000)⟩, ⟨478, true, (143227/1000000)⟩, ⟨27, true, (16001/125000)⟩, ⟨456, true, (6287/40000)⟩, ⟨378, true, (23787/250000)⟩, ⟨457, true, (25387/200000)⟩, ⟨679, true, (34971/250000)⟩, ⟨179, true, (153477/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 38, 6, 75, 44, 43, 49], ⟨37, true, (4217/20000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 39, 7, 76, 13, 95, 21], ⟨237, true, (10019/62500)⟩⟩, ⟨.polynomial 43, [11, 28], ⟨39, true, (178843/250000)⟩⟩, ⟨.polynomial 44, [12, 78], ⟨89, true, (43953/62500)⟩⟩, ⟨.polynomial 45, [15, 80], ⟨124, true, (709007/1000000)⟩⟩, ⟨.polynomial 0, [76, 13, 85], ⟨37, false, (386171/1000000)⟩⟩, ⟨.polynomial 0, [77, 5, 86], ⟨79, false, (524869/1000000)⟩⟩, ⟨.polynomial 48, [42, 36, 7], ⟨58, true, (481143/1000000)⟩⟩]
def state34 : List Endpoint := [⟨58, true, (481143/1000000)⟩, ⟨79, false, (524869/1000000)⟩, ⟨37, false, (386171/1000000)⟩, ⟨124, true, (709007/1000000)⟩, ⟨89, true, (43953/62500)⟩, ⟨39, true, (178843/250000)⟩, ⟨237, true, (10019/62500)⟩, ⟨37, true, (4217/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨58, true, (481143/1000000)⟩, ⟨79, false, (524869/1000000)⟩, ⟨37, false, (386171/1000000)⟩, ⟨124, true, (709007/1000000)⟩, ⟨89, true, (43953/62500)⟩, ⟨39, true, (178843/250000)⟩, ⟨237, true, (10019/62500)⟩, ⟨37, true, (4217/20000)⟩, ⟨578, true, (148999/1000000)⟩, ⟨478, true, (143227/1000000)⟩, ⟨27, true, (16001/125000)⟩, ⟨456, true, (6287/40000)⟩, ⟨378, true, (23787/250000)⟩, ⟨457, true, (25387/200000)⟩, ⟨679, true, (34971/250000)⟩, ⟨179, true, (153477/1000000)⟩, ⟨79, true, (87387/250000)⟩, ⟨67, true, (51699/500000)⟩, ⟨689, false, (610329/1000000)⟩, ⟨467, true, (109157/1000000)⟩, ⟨267, true, (132007/1000000)⟩, ⟨567, true, (142731/1000000)⟩, ⟨489, true, (27677/200000)⟩, ⟨125, true, (422319/1000000)⟩, ⟨59, true, (5606/15625)⟩, ⟨14, true, (191853/500000)⟩, ⟨369, false, (558523/1000000)⟩, ⟨13, true, (90799/250000)⟩, ⟨367, true, (26281/250000)⟩, ⟨78, true, (83453/500000)⟩, ⟨357, true, (121751/1000000)⟩, ⟨279, true, (6711/40000)⟩, ⟨389, true, (13991/125000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 30, 31, 32, 33, 34, 37, 39, 41, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [71, 17, 50], ⟨17, true, (144699/500000)⟩⟩, ⟨.polynomial 69, [7, 32, 55], ⟨239, true, (421079/1000000)⟩⟩, ⟨.polynomial 50, [69, 68, 15], ⟨245, true, (62587/200000)⟩⟩, ⟨.polynomial 52, [68, 23, 53], ⟨127, true, (318007/1000000)⟩⟩, ⟨.polynomial 53, [34, 32, 25], ⟨356, true, (184803/500000)⟩⟩, ⟨.polynomial 54, [60, 59, 20], ⟨139, true, (339477/1000000)⟩⟩, ⟨.polynomial 55, [25, 15, 55], ⟨468, true, (43173/125000)⟩⟩, ⟨.polynomial 56, [28, 15, 56], ⟨568, true, (38473/100000)⟩⟩]
def state35 : List Endpoint := [⟨568, true, (38473/100000)⟩, ⟨468, true, (43173/125000)⟩, ⟨139, true, (339477/1000000)⟩, ⟨356, true, (184803/500000)⟩, ⟨127, true, (318007/1000000)⟩, ⟨245, true, (62587/200000)⟩, ⟨239, true, (421079/1000000)⟩, ⟨17, true, (144699/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [15, 77, 13, 25, 9], ⟨36, true, (89143/500000)⟩⟩, ⟨.polynomial 57, [26, 13, 78, 38, 10], ⟨68, true, (168111/1000000)⟩⟩, ⟨.polynomial 6, [87, 42, 15, 78, 46], ⟨38, true, (51089/500000)⟩⟩, ⟨.polynomial 7, [0, 70, 16, 71, 59], ⟨389, true, (112083/1000000)⟩⟩, ⟨.polynomial 72, [39, 24, 1, 67, 14], ⟨138, true, (57047/500000)⟩⟩, ⟨.polynomial 8, [16, 69, 78, 74, 50], ⟨146, true, (40541/250000)⟩⟩, ⟨.polynomial 11, [13, 68, 30, 69, 16], ⟨179, true, (76937/500000)⟩⟩, ⟨.polynomial 73, [44, 69, 31, 27, 17], ⟨789, true, (126319/1000000)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (126319/1000000)⟩, ⟨179, true, (76937/500000)⟩, ⟨146, true, (40541/250000)⟩, ⟨138, true, (57047/500000)⟩, ⟨389, true, (112083/1000000)⟩, ⟨38, true, (51089/500000)⟩, ⟨68, true, (168111/1000000)⟩, ⟨36, true, (89143/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [21, 68, 40, 75, 59], ⟨359, true, (301/1600)⟩⟩, ⟨.polynomial 15, [41, 39, 21, 69, 60], ⟨589, true, (34269/250000)⟩⟩, ⟨.polynomial 17, [15, 89, 71, 93, 21, 90, 52], ⟨46, true, (64349/500000)⟩⟩, ⟨.polynomial 18, [16, 18, 72, 29, 42, 92, 54], ⟨57, true, (166171/1000000)⟩⟩, ⟨.polynomial 59, [78, 89, 76, 44, 15, 90, 65], ⟨156, true, (141181/1000000)⟩⟩, ⟨.polynomial 19, [4, 31, 45, 27, 26, 87, 68], ⟨279, true, (168997/1000000)⟩⟩, ⟨.polynomial 20, [94, 16, 91, 80, 46, 78, 68], ⟨569, true, (173029/1000000)⟩⟩, ⟨.polynomial 60, [23, 77, 5, 30, 47, 35, 62], ⟨357, true, (61487/500000)⟩⟩]
def state37 : List Endpoint := [⟨357, true, (61487/500000)⟩, ⟨569, true, (173029/1000000)⟩, ⟨279, true, (168997/1000000)⟩, ⟨156, true, (141181/1000000)⟩, ⟨57, true, (166171/1000000)⟩, ⟨46, true, (64349/500000)⟩, ⟨589, true, (34269/250000)⟩, ⟨359, true, (301/1600)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [49, 78, 23, 83, 97, 18, 69], ⟨147, true, (21261/125000)⟩⟩, ⟨.polynomial 21, [42, 13, 74, 30, 15, 79, 51], ⟨78, true, (83929/500000)⟩⟩, ⟨.polynomial 62, [8, 99, 30, 39, 50, 35, 67], ⟨479, true, (87509/500000)⟩⟩, ⟨.polynomial 70, [104, 4, 25, 99, 101, 22, 72], ⟨256, true, (2986/15625)⟩⟩, ⟨.polynomial 24, [17, 42, 16, 45, 33, 77, 67], ⟨367, true, (105433/1000000)⟩⟩, ⟨.polynomial 71, [20, 100, 85], ⟨13, true, (182143/500000)⟩⟩, ⟨.polynomial 27, [21, 75, 99], ⟨369, false, (557433/1000000)⟩⟩, ⟨.polynomial 28, [12, 102, 17], ⟨14, true, (191931/500000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (191931/500000)⟩, ⟨369, false, (557433/1000000)⟩, ⟨13, true, (182143/500000)⟩, ⟨367, true, (105433/1000000)⟩, ⟨256, true, (2986/15625)⟩, ⟨479, true, (87509/500000)⟩, ⟨78, true, (83929/500000)⟩, ⟨147, true, (21261/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 31, [104, 101, 9], ⟨59, true, (359029/1000000)⟩⟩, ⟨.polynomial 64, [39, 99, 9], ⟨235, true, (188139/500000)⟩⟩, ⟨.polynomial 35, [40, 12, 88], ⟨239, true, (422301/1000000)⟩⟩, ⟨.polynomial 36, [7, 100, 14], ⟨125, true, (85057/200000)⟩⟩, ⟨.polynomial 37, [91, 90, 21], ⟨139, true, (169937/500000)⟩⟩, ⟨.polynomial 38, [8, 91, 51], ⟨369, true, (338317/1000000)⟩⟩, ⟨.polynomial 42, [31, 56], ⟨489, true, (5573/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [84, 93, 55, 46, 115, 76, 72], ⟨127, false, (531901/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, false, (531901/1000000)⟩, ⟨489, true, (5573/40000)⟩, ⟨369, true, (338317/1000000)⟩, ⟨139, true, (169937/500000)⟩, ⟨125, true, (85057/200000)⟩, ⟨239, true, (422301/1000000)⟩, ⟨235, true, (188139/500000)⟩, ⟨59, true, (359029/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨127, false, (531901/1000000)⟩, ⟨489, true, (5573/40000)⟩, ⟨369, true, (338317/1000000)⟩, ⟨139, true, (169937/500000)⟩, ⟨125, true, (85057/200000)⟩, ⟨239, true, (422301/1000000)⟩, ⟨235, true, (188139/500000)⟩, ⟨59, true, (359029/1000000)⟩, ⟨14, true, (191931/500000)⟩, ⟨369, false, (557433/1000000)⟩, ⟨13, true, (182143/500000)⟩, ⟨367, true, (105433/1000000)⟩, ⟨479, true, (87509/500000)⟩, ⟨78, true, (83929/500000)⟩, ⟨147, true, (21261/125000)⟩, ⟨357, true, (61487/500000)⟩, ⟨569, true, (173029/1000000)⟩, ⟨279, true, (168997/1000000)⟩, ⟨156, true, (141181/1000000)⟩, ⟨57, true, (166171/1000000)⟩, ⟨589, true, (34269/250000)⟩, ⟨789, true, (126319/1000000)⟩, ⟨138, true, (57047/500000)⟩, ⟨389, true, (112083/1000000)⟩, ⟨38, true, (51089/500000)⟩, ⟨36, true, (89143/500000)⟩, ⟨568, true, (38473/100000)⟩, ⟨468, true, (43173/125000)⟩, ⟨127, true, (318007/1000000)⟩, ⟨245, true, (62587/200000)⟩, ⟨39, true, (178843/250000)⟩, ⟨237, true, (10019/62500)⟩, ⟨478, true, (143227/1000000)⟩, ⟨27, true, (16001/125000)⟩, ⟨456, true, (6287/40000)⟩, ⟨457, true, (25387/200000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 31, 32, 33, 36, 37, 45, 46, 49, 50, 51, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [47, 32, 13, 76, 75, 34, 26], ⟨567, true, (143337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [46, 19, 75, 76, 34, 70, 29], ⟨267, true, (66097/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [45, 18, 74, 77, 82, 8, 7], ⟨236, true, (179319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [46, 19, 75, 78, 79, 38, 15], ⟨467, true, (109339/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [47, 20, 76, 79, 46, 24], ⟨689, false, (610163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [46, 20, 74, 36, 83, 30, 80], ⟨67, true, (103533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [47, 21, 75, 37, 83, 36, 13], ⟨79, true, (87483/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [48, 22, 76, 38, 73, 9, 23], ⟨679, true, (8771/62500)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (8771/62500)⟩, ⟨79, true, (87483/250000)⟩, ⟨67, true, (103533/1000000)⟩, ⟨689, false, (610163/1000000)⟩, ⟨467, true, (109339/1000000)⟩, ⟨236, true, (179319/1000000)⟩, ⟨267, true, (66097/500000)⟩, ⟨567, true, (143337/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [47, 65, 25, 39, 37, 73, 63], ⟨457, true, (12701/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 23, 37, 79, 80, 72, 31], ⟨378, true, (47619/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [10, 63, 8, 78, 39, 66, 1], ⟨456, true, (157239/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [20, 3, 68, 22, 91, 89, 88], ⟨27, true, (6409/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [21, 4, 69, 23, 75, 39, 13], ⟨478, true, (35967/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [22, 5, 70, 24, 73, 39, 33], ⟨578, true, (150007/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 35, 6, 66, 39, 38, 44], ⟨37, true, (52849/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 36, 7, 67, 12, 86, 20], ⟨237, true, (161061/1000000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (161061/1000000)⟩, ⟨37, true, (52849/250000)⟩, ⟨578, true, (150007/1000000)⟩, ⟨478, true, (35967/250000)⟩, ⟨27, true, (6409/50000)⟩, ⟨456, true, (157239/1000000)⟩, ⟨378, true, (47619/500000)⟩, ⟨457, true, (12701/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [10, 27], ⟨39, true, (89477/125000)⟩⟩, ⟨.polynomial 44, [11, 69], ⟨89, true, (703383/1000000)⟩⟩, ⟨.polynomial 45, [14, 71], ⟨124, true, (709189/1000000)⟩⟩, ⟨.polynomial 0, [67, 12, 76], ⟨37, false, (385787/1000000)⟩⟩, ⟨.polynomial 0, [68, 5, 77], ⟨79, false, (524323/1000000)⟩⟩, ⟨.polynomial 48, [40, 34, 7], ⟨58, true, (121009/250000)⟩⟩, ⟨.polynomial 49, [96, 16, 75], ⟨17, true, (289533/1000000)⟩⟩, ⟨.polynomial 69, [7, 40, 80], ⟨239, true, (211529/500000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (211529/500000)⟩, ⟨17, true, (289533/1000000)⟩, ⟨58, true, (121009/250000)⟩, ⟨79, false, (524323/1000000)⟩, ⟨37, false, (385787/1000000)⟩, ⟨124, true, (709189/1000000)⟩, ⟨89, true, (703383/1000000)⟩, ⟨39, true, (89477/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [94, 93, 15], ⟨245, true, (31301/100000)⟩⟩, ⟨.polynomial 52, [93, 23, 78], ⟨127, true, (159097/500000)⟩⟩, ⟨.polynomial 53, [41, 37, 25], ⟨356, true, (11617/31250)⟩⟩, ⟨.polynomial 55, [23, 14, 79], ⟨468, true, (346207/1000000)⟩⟩, ⟨.polynomial 56, [27, 14, 80], ⟨568, true, (48293/125000)⟩⟩, ⟨.polynomial 66, [14, 101, 12, 23, 8], ⟨36, true, (4471/25000)⟩⟩, ⟨.polynomial 57, [24, 12, 102, 43, 9], ⟨68, true, (168663/1000000)⟩⟩, ⟨.polynomial 6, [111, 54, 14, 102, 70], ⟨38, true, (25563/250000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (25563/250000)⟩, ⟨68, true, (168663/1000000)⟩, ⟨36, true, (4471/25000)⟩, ⟨568, true, (48293/125000)⟩, ⟨468, true, (346207/1000000)⟩, ⟨356, true, (11617/31250)⟩, ⟨127, true, (159097/500000)⟩, ⟨245, true, (31301/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨38, true, (25563/250000)⟩, ⟨68, true, (168663/1000000)⟩, ⟨36, true, (4471/25000)⟩, ⟨568, true, (48293/125000)⟩, ⟨468, true, (346207/1000000)⟩, ⟨356, true, (11617/31250)⟩, ⟨127, true, (159097/500000)⟩, ⟨245, true, (31301/100000)⟩, ⟨239, true, (211529/500000)⟩, ⟨17, true, (289533/1000000)⟩, ⟨58, true, (121009/250000)⟩, ⟨37, false, (385787/1000000)⟩, ⟨124, true, (709189/1000000)⟩, ⟨89, true, (703383/1000000)⟩, ⟨39, true, (89477/125000)⟩, ⟨237, true, (161061/1000000)⟩, ⟨37, true, (52849/250000)⟩, ⟨478, true, (35967/250000)⟩, ⟨27, true, (6409/50000)⟩, ⟨456, true, (157239/1000000)⟩, ⟨378, true, (47619/500000)⟩, ⟨457, true, (12701/100000)⟩, ⟨679, true, (8771/62500)⟩, ⟨79, true, (87483/250000)⟩, ⟨67, true, (103533/1000000)⟩, ⟨689, false, (610163/1000000)⟩, ⟨489, true, (5573/40000)⟩, ⟨139, true, (169937/500000)⟩, ⟨125, true, (85057/200000)⟩, ⟨59, true, (359029/1000000)⟩, ⟨14, true, (191931/500000)⟩, ⟨369, false, (557433/1000000)⟩, ⟨13, true, (182143/500000)⟩, ⟨78, true, (83929/500000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 35, 36, 39, 40, 41, 42, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 7, [0, 60, 14, 61, 49], ⟨389, true, (28039/250000)⟩⟩, ⟨.polynomial 72, [33, 21, 1, 57, 12], ⟨138, true, (114579/1000000)⟩⟩, ⟨.polynomial 8, [14, 59, 68, 64, 40], ⟨146, true, (16219/100000)⟩⟩, ⟨.polynomial 11, [12, 58, 26, 59, 14], ⟨179, true, (154153/1000000)⟩⟩, ⟨.polynomial 73, [37, 59, 27, 24, 15], ⟨789, true, (126851/1000000)⟩⟩, ⟨.polynomial 13, [19, 58, 34, 65, 49], ⟨359, true, (188249/1000000)⟩⟩, ⟨.polynomial 15, [35, 32, 19, 59, 50], ⟨589, true, (137533/1000000)⟩⟩, ⟨.polynomial 17, [14, 79, 61, 83, 19, 80, 42], ⟨46, true, (128727/1000000)⟩⟩]
def state44 : List Endpoint := [⟨46, true, (128727/1000000)⟩, ⟨589, true, (137533/1000000)⟩, ⟨359, true, (188249/1000000)⟩, ⟨789, true, (126851/1000000)⟩, ⟨179, true, (154153/1000000)⟩, ⟨146, true, (16219/100000)⟩, ⟨138, true, (114579/1000000)⟩, ⟨389, true, (28039/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 18, [15, 17, 62, 26, 36, 82, 44], ⟨57, true, (166583/1000000)⟩⟩, ⟨.polynomial 59, [68, 79, 66, 38, 14, 80, 55], ⟨156, true, (17681/125000)⟩⟩, ⟨.polynomial 19, [4, 28, 39, 25, 24, 77, 58], ⟨279, true, (84727/500000)⟩⟩, ⟨.polynomial 20, [84, 38, 81, 70, 40, 68, 58], ⟨569, true, (173119/1000000)⟩⟩, ⟨.polynomial 60, [22, 67, 5, 28, 41, 32, 52], ⟨357, true, (6177/50000)⟩⟩, ⟨.polynomial 61, [43, 68, 22, 73, 87, 40, 59], ⟨147, true, (10637/62500)⟩⟩, ⟨.polynomial 21, [38, 13, 64, 28, 15, 69, 45], ⟨78, true, (84197/500000)⟩⟩, ⟨.polynomial 62, [8, 89, 28, 36, 44, 32, 57], ⟨479, true, (175449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨479, true, (175449/1000000)⟩, ⟨78, true, (84197/500000)⟩, ⟨147, true, (10637/62500)⟩, ⟨357, true, (6177/50000)⟩, ⟨569, true, (173119/1000000)⟩, ⟨279, true, (84727/500000)⟩, ⟨156, true, (17681/125000)⟩, ⟨57, true, (166583/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 70, [94, 4, 24, 89, 91, 21, 62], ⟨256, true, (24007/125000)⟩⟩, ⟨.polynomial 24, [17, 39, 16, 41, 31, 67, 57], ⟨367, true, (105571/1000000)⟩⟩, ⟨.polynomial 71, [20, 90, 75], ⟨13, true, (9121/25000)⟩⟩, ⟨.polynomial 27, [21, 65, 89], ⟨369, false, (556879/1000000)⟩⟩, ⟨.polynomial 28, [12, 92, 17], ⟨14, true, (383917/1000000)⟩⟩, ⟨.polynomial 31, [94, 91, 9], ⟨59, true, (359119/1000000)⟩⟩, ⟨.polynomial 64, [37, 89, 9], ⟨235, true, (377601/1000000)⟩⟩, ⟨.polynomial 35, [38, 12, 78], ⟨239, true, (84703/200000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (84703/200000)⟩, ⟨235, true, (377601/1000000)⟩, ⟨59, true, (359119/1000000)⟩, ⟨14, true, (383917/1000000)⟩, ⟨369, false, (556879/1000000)⟩, ⟨13, true, (9121/25000)⟩, ⟨367, true, (105571/1000000)⟩, ⟨256, true, (24007/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [7, 90, 14], ⟨125, true, (53313/125000)⟩⟩, ⟨.polynomial 37, [81, 80, 21], ⟨139, true, (340153/1000000)⟩⟩, ⟨.polynomial 38, [8, 81, 48], ⟨369, true, (338907/1000000)⟩⟩, ⟨.polynomial 42, [31, 52], ⟨489, true, (139713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [74, 83, 51, 44, 105, 66, 62], ⟨127, false, (132947/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [74, 46, 14, 103, 102, 48, 32], ⟨567, true, (35899/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [73, 20, 102, 103, 48, 97, 36], ⟨267, true, (8267/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [72, 19, 101, 104, 109, 8, 7], ⟨236, true, (44919/250000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (44919/250000)⟩, ⟨267, true, (8267/62500)⟩, ⟨567, true, (35899/250000)⟩, ⟨127, false, (132947/250000)⟩, ⟨489, true, (139713/1000000)⟩, ⟨369, true, (338907/1000000)⟩, ⟨139, true, (340153/1000000)⟩, ⟨125, true, (53313/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨236, true, (44919/250000)⟩, ⟨267, true, (8267/62500)⟩, ⟨567, true, (35899/250000)⟩, ⟨127, false, (132947/250000)⟩, ⟨489, true, (139713/1000000)⟩, ⟨369, true, (338907/1000000)⟩, ⟨139, true, (340153/1000000)⟩, ⟨125, true, (53313/125000)⟩, ⟨239, true, (84703/200000)⟩, ⟨59, true, (359119/1000000)⟩, ⟨14, true, (383917/1000000)⟩, ⟨369, false, (556879/1000000)⟩, ⟨13, true, (9121/25000)⟩, ⟨367, true, (105571/1000000)⟩, ⟨479, true, (175449/1000000)⟩, ⟨78, true, (84197/500000)⟩, ⟨147, true, (10637/62500)⟩, ⟨357, true, (6177/50000)⟩, ⟨569, true, (173119/1000000)⟩, ⟨279, true, (84727/500000)⟩, ⟨57, true, (166583/1000000)⟩, ⟨589, true, (137533/1000000)⟩, ⟨789, true, (126851/1000000)⟩, ⟨138, true, (114579/1000000)⟩, ⟨389, true, (28039/250000)⟩, ⟨38, true, (25563/250000)⟩, ⟨36, true, (4471/25000)⟩, ⟨568, true, (48293/125000)⟩, ⟨468, true, (346207/1000000)⟩, ⟨127, true, (159097/500000)⟩, ⟨245, true, (31301/100000)⟩, ⟨39, true, (89477/125000)⟩, ⟨237, true, (161061/1000000)⟩, ⟨457, true, (12701/100000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 27, 30, 31, 32, 34, 35, 36, 38, 39, 46, 47, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [41, 18, 70, 73, 74, 33, 14], ⟨467, true, (10941/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [42, 19, 71, 74, 41, 22], ⟨689, false, (610099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [41, 19, 69, 34, 78, 28, 75], ⟨67, true, (103601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [42, 20, 70, 35, 78, 34, 12], ⟨79, true, (350087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [43, 21, 71, 36, 68, 9, 22], ⟨679, true, (35127/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [42, 60, 24, 37, 35, 68, 58], ⟨457, true, (63519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 22, 35, 74, 75, 67, 29], ⟨378, true, (95289/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [10, 58, 8, 73, 37, 61, 1], ⟨456, true, (9829/62500)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (9829/62500)⟩, ⟨378, true, (95289/1000000)⟩, ⟨457, true, (63519/500000)⟩, ⟨679, true, (35127/250000)⟩, ⟨79, true, (350087/1000000)⟩, ⟨67, true, (103601/1000000)⟩, ⟨689, false, (610099/1000000)⟩, ⟨467, true, (10941/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [19, 3, 63, 21, 86, 84, 83], ⟨27, true, (128261/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [20, 4, 64, 22, 70, 37, 13], ⟨478, true, (144141/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [21, 5, 65, 23, 68, 37, 31], ⟨578, true, (150431/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 33, 6, 61, 37, 36, 42], ⟨37, true, (26463/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 34, 7, 62, 12, 81, 20], ⟨237, true, (161403/1000000)⟩⟩, ⟨.polynomial 43, [10, 26], ⟨39, true, (358011/500000)⟩⟩, ⟨.polynomial 44, [11, 64], ⟨89, true, (703451/1000000)⟩⟩, ⟨.polynomial 45, [14, 66], ⟨124, true, (35463/50000)⟩⟩]
def state49 : List Endpoint := [⟨124, true, (35463/50000)⟩, ⟨89, true, (703451/1000000)⟩, ⟨39, true, (358011/500000)⟩, ⟨237, true, (161403/1000000)⟩, ⟨37, true, (26463/125000)⟩, ⟨578, true, (150431/1000000)⟩, ⟨478, true, (144141/1000000)⟩, ⟨27, true, (128261/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 0, [62, 12, 71], ⟨37, false, (12051/31250)⟩⟩, ⟨.polynomial 0, [63, 5, 72], ⟨79, false, (104803/200000)⟩⟩, ⟨.polynomial 48, [38, 33, 7], ⟨58, true, (15169/31250)⟩⟩, ⟨.polynomial 49, [91, 16, 70], ⟨17, true, (289601/1000000)⟩⟩, ⟨.polynomial 69, [7, 39, 75], ⟨239, true, (423857/1000000)⟩⟩, ⟨.polynomial 50, [89, 88, 15], ⟨245, true, (156519/500000)⟩⟩, ⟨.polynomial 52, [88, 23, 73], ⟨127, true, (4973/15625)⟩⟩, ⟨.polynomial 53, [40, 36, 25], ⟨356, true, (372707/1000000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (372707/1000000)⟩, ⟨127, true, (4973/15625)⟩, ⟨245, true, (156519/500000)⟩, ⟨239, true, (423857/1000000)⟩, ⟨17, true, (289601/1000000)⟩, ⟨58, true, (15169/31250)⟩, ⟨79, false, (104803/200000)⟩, ⟨37, false, (12051/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [23, 14, 74], ⟨468, true, (346551/1000000)⟩⟩, ⟨.polynomial 56, [27, 14, 75], ⟨568, true, (387027/1000000)⟩⟩, ⟨.polynomial 66, [14, 96, 12, 23, 8], ⟨36, true, (89567/500000)⟩⟩, ⟨.polynomial 57, [24, 12, 97, 42, 9], ⟨68, true, (84481/500000)⟩⟩, ⟨.polynomial 6, [106, 52, 14, 97, 65], ⟨38, true, (51143/500000)⟩⟩, ⟨.polynomial 7, [0, 89, 15, 90, 78], ⟨389, true, (11219/100000)⟩⟩, ⟨.polynomial 72, [42, 23, 1, 86, 13], ⟨138, true, (57409/500000)⟩⟩, ⟨.polynomial 8, [15, 88, 97, 93, 69], ⟨146, true, (811/5000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (811/5000)⟩, ⟨138, true, (57409/500000)⟩, ⟨389, true, (11219/100000)⟩, ⟨38, true, (51143/500000)⟩, ⟨68, true, (84481/500000)⟩, ⟨36, true, (89567/500000)⟩, ⟨568, true, (387027/1000000)⟩, ⟨468, true, (346551/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 11, [12, 87, 28, 88, 15], ⟨179, true, (38567/250000)⟩⟩, ⟨.polynomial 73, [48, 88, 29, 26, 16], ⟨789, true, (31779/250000)⟩⟩, ⟨.polynomial 13, [20, 87, 43, 94, 78], ⟨359, true, (188299/1000000)⟩⟩, ⟨.polynomial 15, [44, 39, 20, 88, 79], ⟨589, true, (68861/500000)⟩⟩, ⟨.polynomial 17, [14, 108, 90, 112, 20, 109, 71], ⟨46, true, (64369/500000)⟩⟩, ⟨.polynomial 18, [15, 17, 91, 28, 44, 111, 73], ⟨57, true, (166757/1000000)⟩⟩, ⟨.polynomial 59, [97, 108, 95, 47, 14, 109, 84], ⟨156, true, (70783/500000)⟩⟩, ⟨.polynomial 19, [4, 30, 48, 26, 25, 106, 87], ⟨279, true, (84829/500000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (84829/500000)⟩, ⟨156, true, (70783/500000)⟩, ⟨57, true, (166757/1000000)⟩, ⟨46, true, (64369/500000)⟩, ⟨589, true, (68861/500000)⟩, ⟨359, true, (188299/1000000)⟩, ⟨789, true, (31779/250000)⟩, ⟨179, true, (38567/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨279, true, (84829/500000)⟩, ⟨156, true, (70783/500000)⟩, ⟨57, true, (166757/1000000)⟩, ⟨46, true, (64369/500000)⟩, ⟨589, true, (68861/500000)⟩, ⟨789, true, (31779/250000)⟩, ⟨179, true, (38567/250000)⟩, ⟨146, true, (811/5000)⟩, ⟨138, true, (57409/500000)⟩, ⟨389, true, (11219/100000)⟩, ⟨38, true, (51143/500000)⟩, ⟨68, true, (84481/500000)⟩, ⟨36, true, (89567/500000)⟩, ⟨568, true, (387027/1000000)⟩, ⟨468, true, (346551/1000000)⟩, ⟨356, true, (372707/1000000)⟩, ⟨127, true, (4973/15625)⟩, ⟨245, true, (156519/500000)⟩, ⟨239, true, (423857/1000000)⟩, ⟨17, true, (289601/1000000)⟩, ⟨58, true, (15169/31250)⟩, ⟨89, true, (703451/1000000)⟩, ⟨39, true, (358011/500000)⟩, ⟨237, true, (161403/1000000)⟩, ⟨37, true, (26463/125000)⟩, ⟨478, true, (144141/1000000)⟩, ⟨27, true, (128261/1000000)⟩, ⟨456, true, (9829/62500)⟩, ⟨378, true, (95289/1000000)⟩, ⟨457, true, (63519/500000)⟩, ⟨679, true, (35127/250000)⟩, ⟨79, true, (350087/1000000)⟩, ⟨67, true, (103601/1000000)⟩, ⟨689, false, (610099/1000000)⟩, ⟨139, true, (340153/1000000)⟩, ⟨59, true, (359119/1000000)⟩, ⟨14, true, (383917/1000000)⟩, ⟨369, false, (556879/1000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 46, 49, 50, 51, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 20, [77, 34, 74, 63, 35, 61, 51], ⟨569, true, (173171/1000000)⟩⟩, ⟨.polynomial 60, [21, 60, 5, 25, 36, 29, 45], ⟨357, true, (12381/100000)⟩⟩, ⟨.polynomial 61, [38, 61, 21, 66, 80, 36, 52], ⟨147, true, (681/4000)⟩⟩, ⟨.polynomial 21, [35, 12, 57, 25, 14, 62, 40], ⟨78, true, (33733/200000)⟩⟩, ⟨.polynomial 62, [8, 82, 25, 33, 39, 29, 50], ⟨479, true, (43907/250000)⟩⟩, ⟨.polynomial 70, [87, 4, 23, 82, 84, 20, 55], ⟨256, true, (48119/250000)⟩⟩, ⟨.polynomial 24, [16, 36, 15, 38, 28, 60, 50], ⟨367, true, (105631/1000000)⟩⟩, ⟨.polynomial 71, [19, 83, 68], ⟨13, true, (182567/500000)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (182567/500000)⟩, ⟨367, true, (105631/1000000)⟩, ⟨256, true, (48119/250000)⟩, ⟨479, true, (43907/250000)⟩, ⟨78, true, (33733/200000)⟩, ⟨147, true, (681/4000)⟩, ⟨357, true, (12381/100000)⟩, ⟨569, true, (173171/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 27, [20, 58, 82], ⟨369, false, (111317/200000)⟩⟩, ⟨.polynomial 28, [12, 85, 16], ⟨14, true, (191969/500000)⟩⟩, ⟨.polynomial 31, [87, 84, 9], ⟨59, true, (359171/1000000)⟩⟩, ⟨.polynomial 64, [34, 82, 9], ⟨235, true, (378213/1000000)⟩⟩, ⟨.polynomial 35, [35, 12, 71], ⟨239, true, (424061/1000000)⟩⟩, ⟨.polynomial 36, [7, 83, 14], ⟨125, true, (213521/500000)⟩⟩, ⟨.polynomial 37, [74, 73, 20], ⟨139, true, (85067/250000)⟩⟩, ⟨.polynomial 38, [8, 74, 45], ⟨369, true, (339139/1000000)⟩⟩]
def state54 : List Endpoint := [⟨369, true, (339139/1000000)⟩, ⟨139, true, (85067/250000)⟩, ⟨125, true, (213521/500000)⟩, ⟨239, true, (424061/1000000)⟩, ⟨235, true, (378213/1000000)⟩, ⟨59, true, (359171/1000000)⟩, ⟨14, true, (191969/500000)⟩, ⟨369, false, (111317/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [30, 49], ⟨489, true, (69937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,1, false⟩, [67, 76, 48, 41, 98, 59, 55], ⟨127, false, (21269/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [67, 43, 14, 96, 95, 45, 31], ⟨567, true, (143709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 20, 95, 96, 45, 90, 35], ⟨267, true, (66153/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [65, 19, 94, 97, 102, 8, 7], ⟨236, true, (179839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [66, 20, 95, 98, 99, 50, 16], ⟨467, true, (109439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [67, 21, 96, 99, 66, 26], ⟨689, false, (76259/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 21, 94, 46, 103, 35, 100], ⟨67, true, (51819/500000)⟩⟩]
def state55 : List Endpoint := [⟨67, true, (51819/500000)⟩, ⟨689, false, (76259/125000)⟩, ⟨467, true, (109439/1000000)⟩, ⟨236, true, (179839/1000000)⟩, ⟨267, true, (66153/500000)⟩, ⟨567, true, (143709/1000000)⟩, ⟨127, false, (21269/40000)⟩, ⟨489, true, (69937/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [67, 22, 95, 47, 103, 46, 13], ⟨79, true, (4377/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [68, 23, 96, 48, 93, 9, 24], ⟨679, true, (17573/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [67, 85, 26, 49, 43, 93, 83], ⟨457, true, (127049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 24, 43, 99, 100, 92, 35], ⟨378, true, (47657/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [10, 83, 8, 98, 45, 86, 1], ⟨456, true, (6291/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [20, 3, 88, 22, 111, 109, 108], ⟨27, true, (128299/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [21, 4, 89, 23, 95, 44, 13], ⟨478, true, (144261/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [22, 5, 90, 24, 93, 44, 35], ⟨578, true, (18827/125000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (18827/125000)⟩, ⟨478, true, (144261/1000000)⟩, ⟨27, true, (128299/1000000)⟩, ⟨456, true, (6291/40000)⟩, ⟨378, true, (47657/500000)⟩, ⟨457, true, (127049/1000000)⟩, ⟨679, true, (17573/125000)⟩, ⟨79, true, (4377/12500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨578, true, (18827/125000)⟩, ⟨478, true, (144261/1000000)⟩, ⟨27, true, (128299/1000000)⟩, ⟨456, true, (6291/40000)⟩, ⟨378, true, (47657/500000)⟩, ⟨457, true, (127049/1000000)⟩, ⟨679, true, (17573/125000)⟩, ⟨79, true, (4377/12500)⟩, ⟨67, true, (51819/500000)⟩, ⟨689, false, (76259/125000)⟩, ⟨467, true, (109439/1000000)⟩, ⟨236, true, (179839/1000000)⟩, ⟨267, true, (66153/500000)⟩, ⟨567, true, (143709/1000000)⟩, ⟨489, true, (69937/500000)⟩, ⟨139, true, (85067/250000)⟩, ⟨125, true, (213521/500000)⟩, ⟨239, true, (424061/1000000)⟩, ⟨59, true, (359171/1000000)⟩, ⟨14, true, (191969/500000)⟩, ⟨369, false, (111317/200000)⟩, ⟨13, true, (182567/500000)⟩, ⟨367, true, (105631/1000000)⟩, ⟨78, true, (33733/200000)⟩, ⟨357, true, (12381/100000)⟩, ⟨279, true, (84829/500000)⟩, ⟨57, true, (166757/1000000)⟩, ⟨789, true, (31779/250000)⟩, ⟨389, true, (11219/100000)⟩, ⟨38, true, (51143/500000)⟩, ⟨36, true, (89567/500000)⟩, ⟨39, true, (358011/500000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 25, 28, 30, 32, 34, 37, 41, 42, 44, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 27, 6, 47, 30, 29, 31], ⟨37, true, (13241/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 28, 7, 48, 12, 67, 18], ⟨237, true, (161561/1000000)⟩⟩, ⟨.polynomial 43, [10, 24], ⟨39, true, (716119/1000000)⟩⟩, ⟨.polynomial 44, [11, 50], ⟨89, true, (10992/15625)⟩⟩, ⟨.polynomial 45, [14, 52], ⟨124, true, (709289/1000000)⟩⟩, ⟨.polynomial 0, [48, 12, 57], ⟨37, false, (385559/1000000)⟩⟩, ⟨.polynomial 0, [49, 5, 58], ⟨79, false, (523863/1000000)⟩⟩, ⟨.polynomial 48, [33, 30, 7], ⟨58, true, (243019/500000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (243019/500000)⟩, ⟨79, false, (523863/1000000)⟩, ⟨37, false, (385559/1000000)⟩, ⟨124, true, (709289/1000000)⟩, ⟨89, true, (10992/15625)⟩, ⟨39, true, (716119/1000000)⟩, ⟨237, true, (161561/1000000)⟩, ⟨37, true, (13241/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [77, 16, 56], ⟨17, true, (144819/500000)⟩⟩, ⟨.polynomial 69, [7, 34, 61], ⟨239, true, (424219/1000000)⟩⟩, ⟨.polynomial 50, [75, 74, 15], ⟨245, true, (313049/1000000)⟩⟩, ⟨.polynomial 52, [74, 23, 59], ⟨127, true, (159153/500000)⟩⟩, ⟨.polynomial 53, [36, 34, 25], ⟨356, true, (7463/20000)⟩⟩, ⟨.polynomial 55, [23, 14, 60], ⟨468, true, (3467/10000)⟩⟩, ⟨.polynomial 56, [27, 14, 61], ⟨568, true, (15493/40000)⟩⟩, ⟨.polynomial 66, [14, 82, 12, 23, 8], ⟨36, true, (179283/1000000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (179283/1000000)⟩, ⟨568, true, (15493/40000)⟩, ⟨468, true, (3467/10000)⟩, ⟨356, true, (7463/20000)⟩, ⟨127, true, (159153/500000)⟩, ⟨245, true, (313049/1000000)⟩, ⟨239, true, (424219/1000000)⟩, ⟨17, true, (144819/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [24, 12, 83, 39, 9], ⟨68, true, (42279/250000)⟩⟩, ⟨.polynomial 6, [91, 45, 14, 83, 51], ⟨38, true, (51151/500000)⟩⟩, ⟨.polynomial 7, [0, 75, 15, 76, 64], ⟨389, true, (56103/500000)⟩⟩, ⟨.polynomial 72, [40, 23, 1, 72, 13], ⟨138, true, (5747/50000)⟩⟩, ⟨.polynomial 8, [15, 74, 83, 79, 55], ⟨146, true, (40551/250000)⟩⟩, ⟨.polynomial 11, [12, 73, 28, 74, 15], ⟨179, true, (38581/250000)⟩⟩, ⟨.polynomial 73, [45, 74, 29, 26, 16], ⟨789, true, (63623/500000)⟩⟩, ⟨.polynomial 13, [20, 73, 41, 80, 64], ⟨359, true, (7533/40000)⟩⟩]
def state59 : List Endpoint := [⟨359, true, (7533/40000)⟩, ⟨789, true, (63623/500000)⟩, ⟨179, true, (38581/250000)⟩, ⟨146, true, (40551/250000)⟩, ⟨138, true, (5747/50000)⟩, ⟨389, true, (56103/500000)⟩, ⟨38, true, (51151/500000)⟩, ⟨68, true, (42279/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 15, [42, 38, 20, 74, 65], ⟨589, true, (34451/250000)⟩⟩, ⟨.polynomial 17, [14, 94, 76, 98, 20, 95, 57], ⟨46, true, (64371/500000)⟩⟩, ⟨.polynomial 18, [15, 17, 77, 28, 42, 97, 59], ⟨57, true, (41709/250000)⟩⟩, ⟨.polynomial 59, [83, 94, 81, 45, 14, 95, 70], ⟨156, true, (70811/500000)⟩⟩, ⟨.polynomial 19, [4, 30, 46, 26, 25, 92, 73], ⟨279, true, (84877/500000)⟩⟩, ⟨.polynomial 20, [99, 44, 96, 85, 47, 83, 73], ⟨569, true, (34639/200000)⟩⟩, ⟨.polynomial 60, [22, 82, 5, 29, 48, 34, 67], ⟨357, true, (123937/1000000)⟩⟩, ⟨.polynomial 61, [50, 83, 22, 88, 102, 46, 74], ⟨147, true, (170277/1000000)⟩⟩]
def state60 : List Endpoint := [⟨147, true, (170277/1000000)⟩, ⟨357, true, (123937/1000000)⟩, ⟨569, true, (34639/200000)⟩, ⟨279, true, (84877/500000)⟩, ⟨156, true, (70811/500000)⟩, ⟨57, true, (41709/250000)⟩, ⟨46, true, (64371/500000)⟩, ⟨589, true, (34451/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨147, true, (170277/1000000)⟩, ⟨357, true, (123937/1000000)⟩, ⟨569, true, (34639/200000)⟩, ⟨279, true, (84877/500000)⟩, ⟨156, true, (70811/500000)⟩, ⟨57, true, (41709/250000)⟩, ⟨46, true, (64371/500000)⟩, ⟨589, true, (34451/250000)⟩, ⟨789, true, (63623/500000)⟩, ⟨179, true, (38581/250000)⟩, ⟨146, true, (40551/250000)⟩, ⟨138, true, (5747/50000)⟩, ⟨389, true, (56103/500000)⟩, ⟨38, true, (51151/500000)⟩, ⟨68, true, (42279/250000)⟩, ⟨36, true, (179283/1000000)⟩, ⟨568, true, (15493/40000)⟩, ⟨468, true, (3467/10000)⟩, ⟨356, true, (7463/20000)⟩, ⟨127, true, (159153/500000)⟩, ⟨245, true, (313049/1000000)⟩, ⟨239, true, (424219/1000000)⟩, ⟨89, true, (10992/15625)⟩, ⟨39, true, (716119/1000000)⟩, ⟨237, true, (161561/1000000)⟩, ⟨478, true, (144261/1000000)⟩, ⟨27, true, (128299/1000000)⟩, ⟨456, true, (6291/40000)⟩, ⟨457, true, (127049/1000000)⟩, ⟨679, true, (17573/125000)⟩, ⟨67, true, (51819/500000)⟩, ⟨689, false, (76259/125000)⟩, ⟨59, true, (359171/1000000)⟩, ⟨369, false, (111317/200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 29, 30, 33, 34, 35, 37, 38, 40, 41, 50, 52, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 21, [30, 12, 47, 23, 14, 52, 33], ⟨78, true, (168807/1000000)⟩⟩, ⟨.polynomial 62, [8, 70, 23, 29, 33, 26, 40], ⟨479, true, (43927/250000)⟩⟩, ⟨.polynomial 70, [74, 4, 23, 70, 72, 20, 45], ⟨256, true, (48167/250000)⟩⟩, ⟨.polynomial 24, [16, 32, 15, 33, 26, 50, 40], ⟨367, true, (105659/1000000)⟩⟩, ⟨.polynomial 71, [19, 71, 58], ⟨13, true, (365283/1000000)⟩⟩, ⟨.polynomial 27, [20, 48, 71], ⟨369, false, (139109/250000)⟩⟩, ⟨.polynomial 28, [12, 73, 16], ⟨14, true, (191973/500000)⟩⟩, ⟨.polynomial 31, [75, 73, 9], ⟨59, true, (71839/200000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (71839/200000)⟩, ⟨14, true, (191973/500000)⟩, ⟨369, false, (139109/250000)⟩, ⟨13, true, (365283/1000000)⟩, ⟨367, true, (105659/1000000)⟩, ⟨256, true, (48167/250000)⟩, ⟨479, true, (43927/250000)⟩, ⟨78, true, (168807/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [32, 71, 9], ⟨235, true, (189249/500000)⟩⟩, ⟨.polynomial 35, [33, 12, 61], ⟨239, true, (84863/200000)⟩⟩, ⟨.polynomial 36, [7, 72, 14], ⟨125, true, (42729/100000)⟩⟩, ⟨.polynomial 37, [64, 63, 20], ⟨139, true, (85081/250000)⟩⟩, ⟨.polynomial 38, [8, 64, 41], ⟨369, true, (339243/1000000)⟩⟩, ⟨.polynomial 42, [30, 44], ⟨489, true, (139943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [56, 39, 13, 83, 82, 41, 30], ⟨567, true, (1797/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [55, 19, 82, 83, 41, 78, 34], ⟨267, true, (66161/500000)⟩⟩]
def state62 : List Endpoint := [⟨267, true, (66161/500000)⟩, ⟨567, true, (1797/12500)⟩, ⟨489, true, (139943/1000000)⟩, ⟨369, true, (339243/1000000)⟩, ⟨139, true, (85081/250000)⟩, ⟨125, true, (42729/100000)⟩, ⟨239, true, (84863/200000)⟩, ⟨235, true, (189249/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [54, 18, 82, 84, 88, 7, 6], ⟨236, true, (35983/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [55, 19, 83, 85, 86, 45, 15], ⟨467, true, (27363/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [56, 20, 84, 86, 55, 25], ⟨689, false, (610061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [55, 20, 82, 43, 90, 34, 87], ⟨67, true, (12957/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [56, 21, 83, 44, 90, 43, 12], ⟨79, true, (175097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 22, 84, 45, 81, 8, 23], ⟨679, true, (140619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [57, 74, 25, 46, 42, 81, 72], ⟨457, true, (25411/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 23, 42, 87, 88, 81, 34], ⟨378, true, (95327/1000000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (95327/1000000)⟩, ⟨457, true, (25411/200000)⟩, ⟨679, true, (140619/1000000)⟩, ⟨79, true, (175097/500000)⟩, ⟨67, true, (12957/125000)⟩, ⟨689, false, (610061/1000000)⟩, ⟨467, true, (27363/250000)⟩, ⟨236, true, (35983/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [18, 2, 76, 20, 96, 95, 94], ⟨27, true, (64159/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [19, 3, 77, 21, 83, 42, 11], ⟨478, true, (28863/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [20, 4, 78, 22, 81, 42, 33], ⟨578, true, (150699/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 35, 5, 74, 42, 40, 50], ⟨37, true, (211931/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 36, 6, 75, 11, 93, 18], ⟨237, true, (32327/200000)⟩⟩, ⟨.polynomial 43, [9, 25], ⟨39, true, (143233/200000)⟩⟩, ⟨.polynomial 44, [10, 77], ⟨89, true, (351753/500000)⟩⟩, ⟨.polynomial 0, [74, 10, 83], ⟨37, false, (15421/40000)⟩⟩]
def state64 : List Endpoint := [⟨37, false, (15421/40000)⟩, ⟨89, true, (351753/500000)⟩, ⟨39, true, (143233/200000)⟩, ⟨237, true, (32327/200000)⟩, ⟨37, true, (211931/1000000)⟩, ⟨578, true, (150699/1000000)⟩, ⟨478, true, (28863/200000)⟩, ⟨27, true, (64159/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨37, false, (15421/40000)⟩, ⟨89, true, (351753/500000)⟩, ⟨39, true, (143233/200000)⟩, ⟨237, true, (32327/200000)⟩, ⟨37, true, (211931/1000000)⟩, ⟨578, true, (150699/1000000)⟩, ⟨478, true, (28863/200000)⟩, ⟨27, true, (64159/500000)⟩, ⟨378, true, (95327/1000000)⟩, ⟨457, true, (25411/200000)⟩, ⟨679, true, (140619/1000000)⟩, ⟨79, true, (175097/500000)⟩, ⟨67, true, (12957/125000)⟩, ⟨689, false, (610061/1000000)⟩, ⟨467, true, (27363/250000)⟩, ⟨267, true, (66161/500000)⟩, ⟨567, true, (1797/12500)⟩, ⟨489, true, (139943/1000000)⟩, ⟨139, true, (85081/250000)⟩, ⟨125, true, (42729/100000)⟩, ⟨59, true, (71839/200000)⟩, ⟨14, true, (191973/500000)⟩, ⟨369, false, (139109/250000)⟩, ⟨13, true, (365283/1000000)⟩, ⟨78, true, (168807/1000000)⟩, ⟨57, true, (41709/250000)⟩, ⟨389, true, (56103/500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 31, 37, 44, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 0, [34, 4, 43], ⟨79, false, (130947/250000)⟩⟩, ⟨.polynomial 48, [26, 25, 6], ⟨58, true, (243171/500000)⟩⟩, ⟨.polynomial 49, [60, 14, 41], ⟨17, true, (36207/125000)⟩⟩, ⟨.polynomial 50, [58, 57, 12], ⟨245, true, (62611/200000)⟩⟩, ⟨.polynomial 52, [57, 19, 43], ⟨127, true, (159161/500000)⟩⟩, ⟨.polynomial 55, [19, 11, 43], ⟨468, true, (346767/1000000)⟩⟩, ⟨.polynomial 56, [22, 11, 44], ⟨568, true, (387459/1000000)⟩⟩, ⟨.polynomial 66, [11, 64, 9, 19, 6], ⟨36, true, (35871/200000)⟩⟩]
def state65 : List Endpoint := [⟨36, true, (35871/200000)⟩, ⟨568, true, (387459/1000000)⟩, ⟨468, true, (346767/1000000)⟩, ⟨127, true, (159161/500000)⟩, ⟨245, true, (62611/200000)⟩, ⟨17, true, (36207/125000)⟩, ⟨58, true, (243171/500000)⟩, ⟨79, false, (130947/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [20, 9, 65, 32, 7], ⟨68, true, (169193/1000000)⟩⟩, ⟨.polynomial 6, [72, 35, 11, 65, 37], ⟨38, true, (10231/100000)⟩⟩, ⟨.polynomial 7, [0, 58, 12, 59, 47], ⟨389, true, (112213/1000000)⟩⟩, ⟨.polynomial 72, [34, 19, 1, 55, 11], ⟨138, true, (57501/500000)⟩⟩, ⟨.polynomial 11, [9, 55, 23, 56, 12], ⟨179, true, (3087/20000)⟩⟩, ⟨.polynomial 73, [37, 56, 24, 21, 13], ⟨789, true, (7957/62500)⟩⟩, ⟨.polynomial 13, [16, 55, 34, 62, 47], ⟨359, true, (94169/500000)⟩⟩, ⟨.polynomial 15, [35, 32, 16, 56, 48], ⟨589, true, (137839/1000000)⟩⟩]
def state66 : List Endpoint := [⟨589, true, (137839/1000000)⟩, ⟨359, true, (94169/500000)⟩, ⟨789, true, (7957/62500)⟩, ⟨179, true, (3087/20000)⟩, ⟨138, true, (57501/500000)⟩, ⟨389, true, (112213/1000000)⟩, ⟨38, true, (10231/100000)⟩, ⟨68, true, (169193/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 18, [12, 13, 58, 23, 35, 76, 43], ⟨57, true, (83437/500000)⟩⟩, ⟨.polynomial 19, [2, 24, 37, 20, 19, 71, 53], ⟨279, true, (849/5000)⟩⟩, ⟨.polynomial 20, [77, 36, 75, 65, 38, 63, 53], ⟨569, true, (86603/500000)⟩⟩, ⟨.polynomial 60, [17, 62, 3, 23, 39, 27, 49], ⟨357, true, (123997/1000000)⟩⟩, ⟨.polynomial 61, [41, 63, 17, 68, 80, 38, 54], ⟨147, true, (170289/1000000)⟩⟩, ⟨.polynomial 21, [33, 10, 59, 23, 12, 64, 43], ⟨78, true, (84439/500000)⟩⟩, ⟨.polynomial 62, [6, 82, 23, 31, 42, 28, 54], ⟨479, true, (35149/200000)⟩⟩, ⟨.polynomial 24, [13, 33, 12, 35, 25, 61, 53], ⟨367, true, (13209/125000)⟩⟩]
def state67 : List Endpoint := [⟨367, true, (13209/125000)⟩, ⟨479, true, (35149/200000)⟩, ⟨78, true, (84439/500000)⟩, ⟨147, true, (170289/1000000)⟩, ⟨357, true, (123997/1000000)⟩, ⟨569, true, (86603/500000)⟩, ⟨279, true, (849/5000)⟩, ⟨57, true, (83437/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 27, [16, 58, 81], ⟨369, false, (139091/250000)⟩⟩, ⟨.polynomial 31, [84, 82, 6], ⟨59, true, (179603/500000)⟩⟩, ⟨.polynomial 64, [29, 80, 6], ⟨235, true, (47329/125000)⟩⟩, ⟨.polynomial 35, [30, 9, 70], ⟨239, true, (84887/200000)⟩⟩, ⟨.polynomial 37, [72, 71, 15], ⟨139, true, (6807/20000)⟩⟩, ⟨.polynomial 38, [5, 72, 39], ⟨369, true, (339291/1000000)⟩⟩, ⟨.polynomial 42, [24, 43], ⟨489, true, (69987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [62, 12, 88, 90, 94, 4, 3], ⟨236, true, (179951/1000000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (179951/1000000)⟩, ⟨489, true, (69987/500000)⟩, ⟨369, true, (339291/1000000)⟩, ⟨139, true, (6807/20000)⟩, ⟨239, true, (84887/200000)⟩, ⟨235, true, (47329/125000)⟩, ⟨59, true, (179603/500000)⟩, ⟨369, false, (139091/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (179951/1000000)⟩, ⟨489, true, (69987/500000)⟩, ⟨369, true, (339291/1000000)⟩, ⟨139, true, (6807/20000)⟩, ⟨239, true, (84887/200000)⟩, ⟨59, true, (179603/500000)⟩, ⟨369, false, (139091/250000)⟩, ⟨367, true, (13209/125000)⟩, ⟨479, true, (35149/200000)⟩, ⟨78, true, (84439/500000)⟩, ⟨147, true, (170289/1000000)⟩, ⟨357, true, (123997/1000000)⟩, ⟨569, true, (86603/500000)⟩, ⟨279, true, (849/5000)⟩, ⟨57, true, (83437/500000)⟩, ⟨589, true, (137839/1000000)⟩, ⟨789, true, (7957/62500)⟩, ⟨138, true, (57501/500000)⟩, ⟨389, true, (112213/1000000)⟩, ⟨38, true, (10231/100000)⟩, ⟨36, true, (35871/200000)⟩, ⟨568, true, (387459/1000000)⟩, ⟨468, true, (346767/1000000)⟩, ⟨127, true, (159161/500000)⟩, ⟨245, true, (62611/200000)⟩, ⟨39, true, (143233/200000)⟩, ⟨237, true, (32327/200000)⟩, ⟨457, true, (25411/200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 34, 35, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [32, 12, 55, 57, 58, 27, 8], ⟨467, true, (54729/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [33, 13, 56, 58, 32, 16], ⟨689, false, (76257/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [32, 13, 54, 28, 62, 22, 59], ⟨67, true, (20733/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [33, 14, 55, 29, 53, 5, 15], ⟨679, true, (28127/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [33, 47, 17, 30, 28, 53, 46], ⟨457, true, (127057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [33, 15, 28, 58, 59, 53, 22], ⟨378, true, (47667/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [12, 2, 49, 13, 67, 66, 65], ⟨27, true, (128327/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [13, 3, 50, 14, 55, 29, 8], ⟨478, true, (7217/50000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (7217/50000)⟩, ⟨27, true, (128327/1000000)⟩, ⟨378, true, (47667/500000)⟩, ⟨457, true, (127057/1000000)⟩, ⟨679, true, (28127/200000)⟩, ⟨67, true, (20733/200000)⟩, ⟨689, false, (76257/125000)⟩, ⟨467, true, (54729/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [14, 4, 51, 15, 53, 29, 23], ⟨578, true, (150737/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 25, 5, 48, 29, 28, 34], ⟨37, true, (211967/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 26, 6, 49, 10, 64, 14], ⟨237, true, (161671/1000000)⟩⟩, ⟨.polynomial 43, [8, 18], ⟨39, true, (716187/1000000)⟩⟩, ⟨.polynomial 44, [9, 51], ⟨89, true, (140703/200000)⟩⟩, ⟨.polynomial 45, [12, 53], ⟨124, true, (177327/250000)⟩⟩, ⟨.polynomial 0, [49, 4, 57], ⟨79, false, (65469/125000)⟩⟩, ⟨.polynomial 48, [29, 24, 6], ⟨58, true, (486489/1000000)⟩⟩]
def state70 : List Endpoint := [⟨58, true, (486489/1000000)⟩, ⟨79, false, (65469/125000)⟩, ⟨124, true, (177327/250000)⟩, ⟨89, true, (140703/200000)⟩, ⟨39, true, (716187/1000000)⟩, ⟨237, true, (161671/1000000)⟩, ⟨37, true, (211967/1000000)⟩, ⟨578, true, (150737/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨58, true, (486489/1000000)⟩, ⟨79, false, (65469/125000)⟩, ⟨124, true, (177327/250000)⟩, ⟨89, true, (140703/200000)⟩, ⟨39, true, (716187/1000000)⟩, ⟨237, true, (161671/1000000)⟩, ⟨37, true, (211967/1000000)⟩, ⟨478, true, (7217/50000)⟩, ⟨27, true, (128327/1000000)⟩, ⟨378, true, (47667/500000)⟩, ⟨457, true, (127057/1000000)⟩, ⟨67, true, (20733/200000)⟩, ⟨489, true, (69987/500000)⟩, ⟨139, true, (6807/20000)⟩, ⟨59, true, (179603/500000)⟩, ⟨369, false, (139091/250000)⟩, ⟨78, true, (84439/500000)⟩, ⟨389, true, (112213/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (351565562569/1380500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 17, 19, 21, 22, 25, 34, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 57, [11, 3, 39, 16, 1], ⟨68, true, (169231/1000000)⟩⟩, ⟨.polynomial 6, [45, 18, 5, 39, 19], ⟨38, true, (102313/1000000)⟩⟩, ⟨.polynomial 7, [0, 35, 6, 36, 28], ⟨389, true, (112217/1000000)⟩⟩, ⟨.polynomial 13, [7, 32, 17, 36, 26], ⟨359, true, (23543/125000)⟩⟩, ⟨.polynomial 15, [18, 16, 7, 33, 27], ⟨589, true, (27571/200000)⟩⟩, ⟨.polynomial 19, [1, 13, 19, 10, 9, 42, 30], ⟨279, true, (84911/500000)⟩⟩, ⟨.polynomial 20, [47, 19, 45, 38, 20, 37, 30], ⟨569, true, (43303/250000)⟩⟩, ⟨.polynomial 60, [7, 37, 2, 13, 21, 16, 27], ⟨357, true, (62013/500000)⟩⟩]
def state71 : List Endpoint := [⟨357, true, (62013/500000)⟩, ⟨569, true, (43303/250000)⟩, ⟨279, true, (84911/500000)⟩, ⟨589, true, (27571/200000)⟩, ⟨359, true, (23543/125000)⟩, ⟨389, true, (112217/1000000)⟩, ⟨38, true, (102313/1000000)⟩, ⟨68, true, (169231/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 21, [19, 5, 35, 12, 7, 38, 23], ⟨78, true, (10557/62500)⟩⟩, ⟨.polynomial 62, [4, 51, 12, 19, 23, 16, 31], ⟨479, true, (87881/500000)⟩⟩, ⟨.polynomial 30, [52, 1, 17], ⟨48, true, (101563/250000)⟩⟩, ⟨.polynomial 31, [52, 50, 4], ⟨59, true, (89803/250000)⟩⟩, ⟨.polynomial 35, [17, 6, 42], ⟨239, true, (424493/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [34, 6, 52, 54, 55, 23, 3], ⟨467, true, (109461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [33, 6, 51, 19, 57, 18, 2], ⟨79, true, (175109/500000)⟩⟩]
def state72 : List Endpoint := [⟨79, true, (175109/500000)⟩, ⟨467, true, (109461/1000000)⟩, ⟨239, true, (424493/1000000)⟩, ⟨59, true, (89803/250000)⟩, ⟨48, true, (101563/250000)⟩, ⟨479, true, (87881/500000)⟩, ⟨78, true, (10557/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-716187/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-101563/250000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-140703/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-89803/250000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-424493/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-177327/250000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-10557/62500),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-109461/1000000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-62013/500000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-175109/500000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (716187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((716187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (101563/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((101563/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (140703/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((140703/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (89803/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((89803/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (424493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((424493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (177327/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((177327/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (10557/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((10557/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (109461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((109461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (62013/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((62013/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (175109/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((175109/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((6503/50000),(388119/1000000)), ((15951/100000),(7039/15625)), ((376403/500000),(874517/1000000)), ((533841/1000000),(217777/250000)), ((140921/250000),(874517/1000000)), ((576437/1000000),(217777/250000)), ((129741/1000000),(365651/1000000)), ((358731/1000000),(320063/500000)), ((217721/500000),(649331/1000000)), ((80369/250000),(610559/1000000)), ((448203/500000),1), ((6503/50000),(58141/125000)), ((30597/200000),(92647/200000)), ((43909/50000),1)]

def box0 : Box := [((31/251),(414419/1000000)), ((31/251),(481619/1000000)), ((149621/200000),(220/251)), ((529757/1000000),(220/251)), ((266667/500000),(220/251)), ((22613/40000),(220/251)), ((31/251),(98457/250000)), ((88279/250000),(161721/250000)), ((193483/500000),(156699/200000)), ((109701/500000),(694503/1000000)), ((401323/500000),1), ((31/251),(470243/1000000)), ((31/251),(233333/500000)), ((871611/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(414419/1000000)⟩, ⟨0,2,true,(149621/200000)⟩, ⟨0,13,true,(871611/1000000)⟩, ⟨1,3,true,(529757/1000000)⟩, ⟨1,11,false,(470243/1000000)⟩, ⟨2,10,true,(401323/500000)⟩, ⟨3,4,true,(266667/500000)⟩, ⟨3,12,false,(233333/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(414419/1000000)), ((31/251),(226001/500000)), ((149621/200000),(220/251)), ((529757/1000000),(220/251)), ((266667/500000),(220/251)), ((35713/62500),(872123/1000000)), ((124229/1000000),(98457/250000)), ((88279/250000),(642409/1000000)), ((193483/500000),(156699/200000)), ((292417/1000000),(694503/1000000)), ((889703/1000000),1), ((31/251),(470243/1000000)), ((149237/1000000),(233333/500000)), ((871611/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(226001/500000)⟩, ⟨5,5,true,(35713/62500)⟩, ⟨6,12,true,(149237/1000000)⟩, ⟨7,10,true,(889703/1000000)⟩, ⟨8,5,false,(872123/1000000)⟩, ⟨9,6,true,(124229/1000000)⟩, ⟨10,7,false,(642409/1000000)⟩, ⟨11,9,true,(292417/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(414419/1000000)), ((31/251),(226001/500000)), ((149621/200000),(220/251)), ((529757/1000000),(872123/1000000)), ((266667/500000),(220/251)), ((35713/62500),(872123/1000000)), ((124229/1000000),(368423/1000000)), ((353839/1000000),(642409/1000000)), ((214163/500000),(331827/500000)), ((292417/1000000),(683453/1000000)), ((889703/1000000),1), ((31/251),(470243/1000000)), ((149237/1000000),(233333/500000)), ((871611/1000000),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(693637/1000000)⟩, ⟨13,7,true,(353839/1000000)⟩, ⟨14,9,false,(683453/1000000)⟩, ⟨15,6,false,(368423/1000000)⟩, ⟨16,8,false,(752469/1000000)⟩, ⟨17,8,false,(331827/500000)⟩, ⟨18,8,true,(214163/500000)⟩, ⟨19,3,false,(872123/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123749/1000000),(414419/1000000)), ((146187/1000000),(226001/500000)), ((149621/200000),(875771/1000000)), ((529757/1000000),(174399/200000)), ((534063/1000000),(875771/1000000)), ((35713/62500),(174399/200000)), ((124229/1000000),(368423/1000000)), ((353839/1000000),(642409/1000000)), ((214163/500000),(331827/500000)), ((292417/1000000),(683453/1000000)), ((889703/1000000),1), ((31/251),(470243/1000000)), ((149237/1000000),(233333/500000)), ((871611/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,false,(875771/1000000)⟩, ⟨21,4,false,(875771/1000000)⟩, ⟨22,3,false,(174399/200000)⟩, ⟨23,5,false,(174399/200000)⟩, ⟨24,1,true,(497/4000)⟩, ⟨25,4,true,(534063/1000000)⟩, ⟨26,0,true,(123749/1000000)⟩, ⟨27,1,true,(146187/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123749/1000000),(390081/1000000)), ((146187/1000000),(225639/500000)), ((30057/40000),(875771/1000000)), ((529757/1000000),(174399/200000)), ((279589/500000),(875771/1000000)), ((35713/62500),(174399/200000)), ((124229/1000000),(368423/1000000)), ((353839/1000000),(642409/1000000)), ((214163/500000),(331827/500000)), ((292417/1000000),(683453/1000000)), ((889703/1000000),1), ((127469/1000000),(465743/1000000)), ((149237/1000000),(46583/100000)), ((437793/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,false,(390081/1000000)⟩, ⟨0,2,true,(30057/40000)⟩, ⟨0,13,true,(437793/500000)⟩, ⟨1,11,false,(465743/1000000)⟩, ⟨3,4,true,(279589/500000)⟩, ⟨3,12,false,(46583/100000)⟩, ⟨28,11,true,(127469/1000000)⟩, ⟨4,1,false,(225639/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123749/1000000),(390081/1000000)), ((146187/1000000),(225639/500000)), ((30057/40000),(875089/1000000)), ((529757/1000000),(174399/200000)), ((279589/500000),(875771/1000000)), ((575511/1000000),(871519/1000000)), ((124369/1000000),(368423/1000000)), ((353839/1000000),(641383/1000000)), ((214163/500000),(331827/500000)), ((147127/500000),(683453/1000000)), ((894413/1000000),1), ((127469/1000000),(465743/1000000)), ((15193/100000),(46583/100000)), ((437793/500000),1)]
def cutGroup5 : List Cut := [⟨5,5,true,(575511/1000000)⟩, ⟨6,12,true,(15193/100000)⟩, ⟨7,2,false,(875089/1000000)⟩, ⟨7,10,true,(894413/1000000)⟩, ⟨8,5,false,(871519/1000000)⟩, ⟨9,6,true,(124369/1000000)⟩, ⟨10,7,false,(641383/1000000)⟩, ⟨11,9,true,(147127/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123749/1000000),(390081/1000000)), ((146187/1000000),(225639/500000)), ((30057/40000),(875089/1000000)), ((529757/1000000),(174399/200000)), ((279589/500000),(875771/1000000)), ((575511/1000000),(871519/1000000)), ((12521/100000),(91903/250000)), ((177189/500000),(641383/1000000)), ((6766/15625),(163183/250000)), ((316077/1000000),(308453/500000)), ((894413/1000000),1), ((127469/1000000),(465743/1000000)), ((15193/100000),(46583/100000)), ((437793/500000),1)]
def cutGroup6 : List Cut := [⟨29,9,true,(316077/1000000)⟩, ⟨12,9,false,(131681/200000)⟩, ⟨13,7,true,(177189/500000)⟩, ⟨14,9,false,(308453/500000)⟩, ⟨30,6,true,(12521/100000)⟩, ⟨15,6,false,(91903/250000)⟩, ⟨17,8,false,(163183/250000)⟩, ⟨18,8,true,(6766/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127589/1000000),(390081/1000000)), ((146187/1000000),(225639/500000)), ((30057/40000),(874989/1000000)), ((529757/1000000),(43569/50000)), ((279589/500000),(874989/1000000)), ((575511/1000000),(43569/50000)), ((12521/100000),(91903/250000)), ((177189/500000),(641383/1000000)), ((6766/15625),(163183/250000)), ((316077/1000000),(308453/500000)), ((894413/1000000),1), ((127589/1000000),(465743/1000000)), ((15193/100000),(46583/100000)), ((437793/500000),1)]
def cutGroup7 : List Cut := [⟨19,3,false,(871519/1000000)⟩, ⟨31,4,false,(875089/1000000)⟩, ⟨32,0,true,(127589/1000000)⟩, ⟨33,11,true,(127589/1000000)⟩, ⟨20,2,false,(874989/1000000)⟩, ⟨21,4,false,(874989/1000000)⟩, ⟨22,3,false,(43569/50000)⟩, ⟨23,5,false,(43569/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63803/500000),(388119/1000000)), ((15951/100000),(225639/500000)), ((376403/500000),(874989/1000000)), ((533841/1000000),(43569/50000)), ((140921/250000),(874989/1000000)), ((575511/1000000),(43569/50000)), ((12521/100000),(91903/250000)), ((177189/500000),(641383/1000000)), ((6766/15625),(163183/250000)), ((316077/1000000),(308453/500000)), ((894413/1000000),1), ((127589/1000000),(58141/125000)), ((15193/100000),(46583/100000)), ((43909/50000),1)]
def cutGroup8 : List Cut := [⟨26,0,true,(63803/500000)⟩, ⟨27,1,true,(15951/100000)⟩, ⟨0,0,false,(388119/1000000)⟩, ⟨0,2,true,(376403/500000)⟩, ⟨0,13,true,(43909/50000)⟩, ⟨1,3,true,(533841/1000000)⟩, ⟨1,11,false,(58141/125000)⟩, ⟨3,4,true,(140921/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63803/500000),(388119/1000000)), ((15951/100000),(7039/15625)), ((376403/500000),(437281/500000)), ((533841/1000000),(43569/50000)), ((140921/250000),(874989/1000000)), ((576437/1000000),(108899/125000)), ((12521/100000),(91903/250000)), ((177189/500000),(641383/1000000)), ((6766/15625),(163183/250000)), ((316077/1000000),(308453/500000)), ((448203/500000),1), ((64991/500000),(58141/125000)), ((30597/200000),(92647/200000)), ((43909/50000),1)]
def cutGroup9 : List Cut := [⟨3,12,false,(92647/200000)⟩, ⟨28,11,true,(64991/500000)⟩, ⟨4,1,false,(7039/15625)⟩, ⟨5,5,true,(576437/1000000)⟩, ⟨6,12,true,(30597/200000)⟩, ⟨7,2,false,(437281/500000)⟩, ⟨7,10,true,(448203/500000)⟩, ⟨8,5,false,(108899/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63803/500000),(388119/1000000)), ((15951/100000),(7039/15625)), ((376403/500000),(437281/500000)), ((533841/1000000),(43569/50000)), ((140921/250000),(874989/1000000)), ((576437/1000000),(108899/125000)), ((129741/1000000),(365651/1000000)), ((358731/1000000),(320063/500000)), ((217721/500000),(649331/1000000)), ((80369/250000),(610559/1000000)), ((448203/500000),1), ((64991/500000),(58141/125000)), ((30597/200000),(92647/200000)), ((43909/50000),1)]
def cutGroup10 : List Cut := [⟨10,7,false,(320063/500000)⟩, ⟨29,9,true,(80369/250000)⟩, ⟨13,7,true,(358731/1000000)⟩, ⟨14,9,false,(610559/1000000)⟩, ⟨30,6,true,(129741/1000000)⟩, ⟨15,6,false,(365651/1000000)⟩, ⟨17,8,false,(649331/1000000)⟩, ⟨18,8,true,(217721/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,3,false,(108899/125000)⟩, ⟨31,4,false,(437281/500000)⟩, ⟨32,0,true,(6503/50000)⟩, ⟨33,11,true,(6503/50000)⟩, ⟨20,2,false,(874517/1000000)⟩, ⟨21,4,false,(874517/1000000)⟩, ⟨22,3,false,(217777/250000)⟩, ⟨23,5,false,(217777/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-110722877167/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((41396130503/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-4127156591/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-60969371981/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((30575628403/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-16463749033/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-21058185991/125000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1133114551/125000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((22831911101/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-66523272657/250000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((21984619773/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32101527759/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-55767716021/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-56415075951/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-27533918611/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-8937327407/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (126866105029/200000000000)⟩, ⟨369, false, (298618198429/500000000000)⟩, ⟨139, false, (318719418883/500000000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨129, false, (115398261203/250000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨79, false, (26779761669/50000000000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨58, false, (43497/50000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨14, false, (92631/125000)⟩, ⟨45, false, (160583777699/250000000000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨13, false, (81007384227/125000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (100449/1000000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (134706135819/1000000000000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (196245424019/500000000000)⟩, ⟨249, true, (117866594477/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10844796861/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (481148120033/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (189498908687/1000000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (126866105029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((126866105029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (298618198429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((298618198429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (318719418883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((318719418883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (4217624801/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((4217624801/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (115398261203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((115398261203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (204966021317/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((204966021317/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217777/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217777/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (715007/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((715007/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (155712079439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((155712079439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (715007/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((715007/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (155712079439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((155712079439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (43497/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((43497/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (26779761669/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((26779761669/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (7846119351/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((7846119351/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (43497/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((43497/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (81007384227/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((81007384227/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (161633512743/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((161633512743/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (92631/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((92631/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (92631/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((92631/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160583777699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160583777699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (20525641577/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((20525641577/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (81007384227/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((81007384227/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874517/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874517/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (810501091313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((810501091313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (455440247941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((455440247941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32223/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32223/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (100449/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-100449/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (73507539103/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-73507539103/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (164877927551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-164877927551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (134706135819/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-134706135819/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (134796518467/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-134796518467/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125483/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125483/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (196245424019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-196245424019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (117866594477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-117866594477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10844796861/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10844796861/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (481148120033/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-481148120033/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (189498908687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-189498908687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (2914664109/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-2914664109/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (339702079241/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-339702079241/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (1,[457, 239]), (-1,[257, 349]), (-1,[247, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (1,[256, 14]), (-1,[56, 124]), (-1,[26, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(-1,[23]), (-1,[39]), (1,[29]), (1,[239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(1,[236, 169]), (-1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,3,4,6⟩
def clause : Clause := [[(1,[39, 469]), (-1,[49, 369]), (-1,[69, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (1,[68, 569]), (-1,[69, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 61, 35], ⟨36, false, (224513/500000)⟩⟩, ⟨.polynomial 1, [21, 61, 35], ⟨37, false, (224513/500000)⟩⟩, ⟨.polynomial 2, [60, 52, 41], ⟨123, true, (294447/1000000)⟩⟩, ⟨.polynomial 2, [11, 53, 42], ⟨236, false, (436849/1000000)⟩⟩, ⟨.polynomial 3, [10, 58, 53], ⟨147, false, (124777/250000)⟩⟩, ⟨.polynomial 4, [83, 71, 81, 80, 25], ⟨25, true, (262477/1000000)⟩⟩, ⟨.polynomial 5, [81, 67, 79, 74, 19], ⟨36, true, (101743/500000)⟩⟩, ⟨.polynomial 5, [82, 68, 80, 75, 6], ⟨59, true, (71113/250000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (71113/250000)⟩, ⟨36, true, (101743/500000)⟩, ⟨25, true, (262477/1000000)⟩, ⟨147, false, (124777/250000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨123, true, (294447/1000000)⟩, ⟨37, false, (224513/500000)⟩, ⟨36, false, (224513/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [76, 67, 75, 69, 21], ⟨68, true, (5441/31250)⟩⟩, ⟨.polynomial 7, [84, 52, 83, 55, 32], ⟨358, true, (96007/1000000)⟩⟩, ⟨.polynomial 8, [84, 52, 83, 53, 33], ⟨389, true, (25413/200000)⟩⟩, ⟨.polynomial 9, [52, 45, 51, 49, 13], ⟨357, true, (2009/20000)⟩⟩, ⟨.polynomial 10, [6, 0, 87, 63, 21], ⟨57, true, (31311/250000)⟩⟩, ⟨.polynomial 11, [80, 44, 5, 45, 32], ⟨589, true, (55423/500000)⟩⟩, ⟨.polynomial 12, [69, 53, 64, 59, 22], ⟨146, true, (184131/1000000)⟩⟩, ⟨.polynomial 13, [67, 54, 65, 56, 23], ⟨156, true, (14641/100000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (14641/100000)⟩, ⟨146, true, (184131/1000000)⟩, ⟨589, true, (55423/500000)⟩, ⟨57, true, (31311/250000)⟩, ⟨357, true, (2009/20000)⟩, ⟨389, true, (25413/200000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨68, true, (5441/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [71, 44, 64, 49, 21], ⟨149, true, (15323/125000)⟩⟩, ⟨.polynomial 15, [87, 66, 81, 71, 12], ⟨27, true, (103973/1000000)⟩⟩, ⟨.polynomial 16, [82, 52, 78, 56, 16], ⟨179, true, (11557/100000)⟩⟩, ⟨.polynomial 17, [88, 5, 78, 51, 33], ⟨489, true, (5487/50000)⟩⟩, ⟨.polynomial 18, [93, 51, 12, 62, 36], ⟨359, true, (97963/500000)⟩⟩, ⟨.polynomial 19, [13, 1, 80, 52, 37], ⟨589, true, (118487/1000000)⟩⟩, ⟨.polynomial 20, [19, 90, 61, 16, 72, 97, 37], ⟨236, true, (177419/1000000)⟩⟩, ⟨.polynomial 21, [73, 10, 50, 17, 72, 91, 38], ⟨267, true, (47839/500000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (47839/500000)⟩, ⟨236, true, (177419/1000000)⟩, ⟨589, true, (118487/1000000)⟩, ⟨359, true, (97963/500000)⟩, ⟨489, true, (5487/50000)⟩, ⟨179, true, (11557/100000)⟩, ⟨27, true, (103973/1000000)⟩, ⟨149, true, (15323/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [80, 89, 57, 101, 79, 92, 29], ⟨46, true, (124991/1000000)⟩⟩, ⟨.polynomial 23, [93, 62, 86, 66, 17, 64, 46], ⟨569, true, (2582/15625)⟩⟩, ⟨.polynomial 24, [88, 63, 86, 65, 87, 64, 47], ⟨679, true, (46711/500000)⟩⟩, ⟨.polynomial 25, [98, 61, 91, 69, 97, 64, 47], ⟨147, true, (175263/1000000)⟩⟩, ⟨.polynomial 26, [90, 17, 53, 101, 19, 62, 29], ⟨78, true, (77483/500000)⟩⟩, ⟨.polynomial 27, [85, 63, 80, 71, 83, 8, 36], ⟨457, true, (104663/1000000)⟩⟩, ⟨.polynomial 28, [60, 19, 55, 72, 59, 64, 31], ⟨478, true, (114579/1000000)⟩⟩, ⟨.polynomial 29, [25, 16, 99, 86, 108, 64, 49], ⟨256, true, (168489/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (168489/1000000)⟩, ⟨478, true, (114579/1000000)⟩, ⟨457, true, (104663/1000000)⟩, ⟨78, true, (77483/500000)⟩, ⟨147, true, (175263/1000000)⟩, ⟨679, true, (46711/500000)⟩, ⟨569, true, (2582/15625)⟩, ⟨46, true, (124991/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [106, 5, 21, 94, 105, 57, 43], ⟨367, true, (20059/200000)⟩⟩, ⟨.polynomial 31, [16, 9, 81, 63, 86, 60, 39], ⟨679, true, (5849/62500)⟩⟩, ⟨.polynomial 32, [68, 25, 94, 70, 107, 59, 34], ⟨37, true, (168179/1000000)⟩⟩, ⟨.polynomial 33, [113, 59, 108], ⟨239, true, (331559/1000000)⟩⟩, ⟨.polynomial 34, [29, 56, 97], ⟨369, false, (26227/50000)⟩⟩, ⟨.polynomial 35, [12, 102, 22], ⟨14, true, (201061/500000)⟩⟩, ⟨.polynomial 36, [106, 103, 22], ⟨15, true, (33241/100000)⟩⟩, ⟨.polynomial 37, [107, 100, 13], ⟨59, true, (21953/62500)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (21953/62500)⟩, ⟨15, true, (33241/100000)⟩, ⟨14, true, (201061/500000)⟩, ⟨369, false, (26227/50000)⟩, ⟨239, true, (331559/1000000)⟩, ⟨37, true, (168179/1000000)⟩, ⟨679, true, (5849/62500)⟩, ⟨367, true, (20059/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [102, 101, 6], ⟨79, true, (8737/31250)⟩⟩, ⟨.polynomial 39, [32, 102, 52], ⟨689, false, (150707/250000)⟩⟩, ⟨.polynomial 40, [19, 92, 81], ⟨123, true, (363419/1000000)⟩⟩, ⟨.polynomial 41, [97, 94, 13], ⟨245, true, (290663/1000000)⟩⟩, ⟨.polynomial 42, [12, 94, 28], ⟨125, true, (407899/1000000)⟩⟩, ⟨.polynomial 43, [95, 21, 72], ⟨127, true, (140839/500000)⟩⟩, ⟨.polynomial 44, [84, 80, 27], ⟨139, true, (30157/100000)⟩⟩, ⟨.polynomial 45, [14, 81, 13], ⟨369, true, (286879/1000000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (286879/1000000)⟩, ⟨139, true, (30157/100000)⟩, ⟨127, true, (140839/500000)⟩, ⟨125, true, (407899/1000000)⟩, ⟨245, true, (290663/1000000)⟩, ⟨123, true, (363419/1000000)⟩, ⟨689, false, (150707/250000)⟩, ⟨79, true, (8737/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨369, true, (286879/1000000)⟩, ⟨139, true, (30157/100000)⟩, ⟨127, true, (140839/500000)⟩, ⟨125, true, (407899/1000000)⟩, ⟨245, true, (290663/1000000)⟩, ⟨123, true, (363419/1000000)⟩, ⟨689, false, (150707/250000)⟩, ⟨79, true, (8737/31250)⟩, ⟨59, true, (21953/62500)⟩, ⟨15, true, (33241/100000)⟩, ⟨14, true, (201061/500000)⟩, ⟨369, false, (26227/50000)⟩, ⟨239, true, (331559/1000000)⟩, ⟨37, true, (168179/1000000)⟩, ⟨367, true, (20059/200000)⟩, ⟨256, true, (168489/1000000)⟩, ⟨478, true, (114579/1000000)⟩, ⟨78, true, (77483/500000)⟩, ⟨147, true, (175263/1000000)⟩, ⟨569, true, (2582/15625)⟩, ⟨46, true, (124991/1000000)⟩, ⟨236, true, (177419/1000000)⟩, ⟨589, true, (118487/1000000)⟩, ⟨359, true, (97963/500000)⟩, ⟨27, true, (103973/1000000)⟩, ⟨149, true, (15323/125000)⟩, ⟨156, true, (14641/100000)⟩, ⟨389, true, (25413/200000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨36, true, (101743/500000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨129, false, (115398261203/250000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨79, false, (26779761669/50000000000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨58, false, (43497/50000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨45, false, (160583777699/250000000000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨13, false, (81007384227/125000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (134706135819/1000000000000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (117866594477/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (481148120033/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (189498908687/1000000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 30, 31, 32, 37, 38, 41, 44, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 105, 107, 109, 111, 113, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [56, 16, 52], ⟨468, true, (300579/1000000)⟩⟩, ⟨.polynomial 47, [9, 41], ⟨579, true, (3347/20000)⟩⟩, ⟨.polynomial 48, [4, 34], ⟨279, true, (7729/50000)⟩⟩, ⟨.polynomial 49, [2, 9], ⟨489, true, (24691/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [54, 70, 86, 17, 13, 67, 63], ⟨157, true, (215403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [52, 65, 12, 18, 91, 28], ⟨357, true, (117091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [53, 66, 13, 19, 89, 74, 63], ⟨457, true, (7187/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 67, 14, 20, 87, 35, 29], ⟨578, true, (144237/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (144237/1000000)⟩, ⟨457, true, (7187/62500)⟩, ⟨357, true, (117091/1000000)⟩, ⟨157, true, (215403/1000000)⟩, ⟨489, true, (24691/200000)⟩, ⟨279, true, (7729/50000)⟩, ⟨579, true, (3347/20000)⟩, ⟨468, true, (300579/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [55, 68, 15, 21, 84, 35], ⟨789, true, (3047/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 35, 88, 90, 33, 81, 11], ⟨267, true, (24511/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [53, 36, 89, 91, 92, 3, 28], ⟨467, true, (107961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [52, 30, 88, 92, 50, 33], ⟨689, false, (2973/5000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [51, 3, 19, 29, 101, 87, 24], ⟨237, true, (27099/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 7, 85, 0, 101, 42, 94], ⟨67, true, (10737/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 8, 86, 1, 101, 98, 22], ⟨79, true, (346669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 9, 87, 2, 85, 16, 70], ⟨179, true, (37647/250000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (37647/250000)⟩, ⟨79, true, (346669/1000000)⟩, ⟨67, true, (10737/100000)⟩, ⟨237, true, (27099/200000)⟩, ⟨689, false, (2973/5000)⟩, ⟨467, true, (107961/1000000)⟩, ⟨267, true, (24511/200000)⟩, ⟨789, true, (3047/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [53, 10, 88, 3, 85, 16, 35], ⟨679, true, (32977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 79, 88, 38, 90, 81, 42], ⟨469, true, (20561/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [54, 80, 89, 39, 21, 81], ⟨156, true, (14871/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [54, 79, 16, 6, 23, 87, 76], ⟨457, true, (31433/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [52, 73, 89, 91, 92, 15, 18], ⟨567, true, (132641/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [32, 4, 81, 35, 110, 109, 108], ⟨27, true, (32141/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, false⟩, [33, 5, 82, 36, 57, 91], ⟨279, false, (108759/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [34, 6, 83, 37, 88, 22, 19], ⟨478, true, (67813/500000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (67813/500000)⟩, ⟨279, false, (108759/250000)⟩, ⟨27, true, (32141/250000)⟩, ⟨567, true, (132641/1000000)⟩, ⟨457, true, (31433/250000)⟩, ⟨156, true, (14871/100000)⟩, ⟨469, true, (20561/100000)⟩, ⟨679, true, (32977/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [12, 15, 7, 76, 53, 109, 108], ⟨37, true, (22471/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [13, 16, 8, 77, 46, 100, 37], ⟨237, true, (4613/31250)⟩⟩, ⟨.polynomial 50, [12, 40], ⟨39, true, (142903/200000)⟩⟩, ⟨.polynomial 51, [13, 79], ⟨89, true, (35361/50000)⟩⟩, ⟨.polynomial 52, [17, 82], ⟨124, true, (707811/1000000)⟩⟩, ⟨.polynomial 53, [4, 111, 95], ⟨34, true, (7069/15625)⟩⟩, ⟨.polynomial 1, [77, 15, 90], ⟨37, false, (381357/1000000)⟩⟩, ⟨.polynomial 1, [78, 6, 91], ⟨79, false, (125829/250000)⟩⟩]
def state9 : List Endpoint := [⟨79, false, (125829/250000)⟩, ⟨37, false, (381357/1000000)⟩, ⟨34, true, (7069/15625)⟩, ⟨124, true, (707811/1000000)⟩, ⟨89, true, (35361/50000)⟩, ⟨39, true, (142903/200000)⟩, ⟨237, true, (4613/31250)⟩, ⟨37, true, (22471/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨79, false, (125829/250000)⟩, ⟨37, false, (381357/1000000)⟩, ⟨34, true, (7069/15625)⟩, ⟨124, true, (707811/1000000)⟩, ⟨89, true, (35361/50000)⟩, ⟨39, true, (142903/200000)⟩, ⟨237, true, (4613/31250)⟩, ⟨37, true, (22471/100000)⟩, ⟨478, true, (67813/500000)⟩, ⟨279, false, (108759/250000)⟩, ⟨27, true, (32141/250000)⟩, ⟨567, true, (132641/1000000)⟩, ⟨457, true, (31433/250000)⟩, ⟨156, true, (14871/100000)⟩, ⟨469, true, (20561/100000)⟩, ⟨679, true, (32977/250000)⟩, ⟨179, true, (37647/250000)⟩, ⟨79, true, (346669/1000000)⟩, ⟨67, true, (10737/100000)⟩, ⟨689, false, (2973/5000)⟩, ⟨467, true, (107961/1000000)⟩, ⟨267, true, (24511/200000)⟩, ⟨578, true, (144237/1000000)⟩, ⟨123, true, (363419/1000000)⟩, ⟨59, true, (21953/62500)⟩, ⟨14, true, (201061/500000)⟩, ⟨369, false, (26227/50000)⟩, ⟨256, true, (168489/1000000)⟩, ⟨78, true, (77483/500000)⟩, ⟨46, true, (124991/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨129, false, (115398261203/250000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨58, false, (43497/50000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨45, false, (160583777699/250000000000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨13, false, (81007384227/125000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (481148120033/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 37, 40, 42, 43, 47, 49, 52, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [78, 28, 8], ⟨48, true, (47949/125000)⟩⟩, ⟨.polynomial 55, [30, 74, 15], ⟨49, true, (423601/1000000)⟩⟩, ⟨.polynomial 56, [77, 20, 56], ⟨17, true, (29337/100000)⟩⟩, ⟨.polynomial 57, [74, 73, 15], ⟨245, true, (77933/250000)⟩⟩, ⟨.polynomial 58, [31, 73, 17], ⟨125, true, (410199/1000000)⟩⟩, ⟨.polynomial 59, [74, 26, 59], ⟨127, true, (61711/200000)⟩⟩, ⟨.polynomial 60, [66, 65, 22], ⟨139, true, (84147/250000)⟩⟩, ⟨.polynomial 61, [27, 15, 59], ⟨468, true, (336587/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (336587/1000000)⟩, ⟨139, true, (84147/250000)⟩, ⟨127, true, (61711/200000)⟩, ⟨125, true, (410199/1000000)⟩, ⟨245, true, (77933/250000)⟩, ⟨17, true, (29337/100000)⟩, ⟨49, true, (423601/1000000)⟩, ⟨48, true, (47949/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [19, 30, 60], ⟨568, true, (184939/500000)⟩⟩, ⟨.polynomial 4, [92, 33, 90, 89, 56], ⟨25, true, (270661/1000000)⟩⟩, ⟨.polynomial 5, [90, 83, 15, 87, 51], ⟨36, true, (103263/500000)⟩⟩, ⟨.polynomial 63, [29, 15, 84, 39, 11], ⟨68, true, (179501/1000000)⟩⟩, ⟨.polynomial 64, [14, 71, 19, 75, 59], ⟨347, true, (70749/500000)⟩⟩, ⟨.polynomial 8, [92, 76, 18, 77, 63], ⟨389, true, (129419/1000000)⟩⟩, ⟨.polynomial 65, [37, 78, 86, 79, 53], ⟨138, true, (134771/1000000)⟩⟩, ⟨.polynomial 11, [91, 71, 39, 72, 61], ⟨589, true, (120517/1000000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (120517/1000000)⟩, ⟨138, true, (134771/1000000)⟩, ⟨389, true, (129419/1000000)⟩, ⟨347, true, (70749/500000)⟩, ⟨68, true, (179501/1000000)⟩, ⟨36, true, (103263/500000)⟩, ⟨25, true, (270661/1000000)⟩, ⟨568, true, (184939/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [19, 77, 85, 81, 53], ⟨146, true, (93097/500000)⟩⟩, ⟨.polynomial 13, [12, 78, 86, 79, 54], ⟨156, true, (74527/500000)⟩⟩, ⟨.polynomial 16, [15, 77, 35, 78, 19], ⟨179, true, (156083/1000000)⟩⟩, ⟨.polynomial 17, [18, 3, 23, 76, 61], ⟨489, true, (25749/200000)⟩⟩, ⟨.polynomial 18, [25, 76, 44, 83, 64], ⟨359, true, (112771/500000)⟩⟩, ⟨.polynomial 66, [38, 7, 25, 80, 68], ⟨789, true, (67377/500000)⟩⟩, ⟨.polynomial 19, [46, 2, 26, 78, 66], ⟨589, true, (68669/500000)⟩⟩, ⟨.polynomial 20, [46, 100, 84, 13, 92, 103, 66], ⟨236, true, (47123/250000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (47123/250000)⟩, ⟨589, true, (68669/500000)⟩, ⟨789, true, (67377/500000)⟩, ⟨359, true, (112771/500000)⟩, ⟨489, true, (25749/200000)⟩, ⟨179, true, (156083/1000000)⟩, ⟨156, true, (74527/500000)⟩, ⟨146, true, (93097/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [20, 99, 82, 106, 27, 101, 58], ⟨46, true, (13027/100000)⟩⟩, ⟨.polynomial 67, [4, 35, 49, 31, 30, 95, 74], ⟨279, true, (168431/1000000)⟩⟩, ⟨.polynomial 68, [82, 36, 50, 97, 24, 96, 35], ⟨45, true, (193127/1000000)⟩⟩, ⟨.polynomial 23, [104, 20, 100, 89, 51, 88, 75], ⟨569, true, (91549/500000)⟩⟩, ⟨.polynomial 25, [53, 87, 25, 91, 106, 21, 75], ⟨147, true, (6297/31250)⟩⟩, ⟨.polynomial 26, [47, 15, 81, 34, 17, 88, 55], ⟨78, true, (92499/500000)⟩⟩, ⟨.polynomial 28, [50, 16, 82, 93, 22, 89, 56], ⟨478, true, (72389/500000)⟩⟩, ⟨.polynomial 30, [110, 46, 17, 49, 36, 83, 71], ⟨367, true, (22007/200000)⟩⟩]
def state13 : List Endpoint := [⟨367, true, (22007/200000)⟩, ⟨478, true, (72389/500000)⟩, ⟨78, true, (92499/500000)⟩, ⟨147, true, (6297/31250)⟩, ⟨569, true, (91549/500000)⟩, ⟨45, true, (193127/1000000)⟩, ⟨279, true, (168431/1000000)⟩, ⟨46, true, (13027/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨367, true, (22007/200000)⟩, ⟨478, true, (72389/500000)⟩, ⟨78, true, (92499/500000)⟩, ⟨147, true, (6297/31250)⟩, ⟨569, true, (91549/500000)⟩, ⟨45, true, (193127/1000000)⟩, ⟨279, true, (168431/1000000)⟩, ⟨46, true, (13027/100000)⟩, ⟨236, true, (47123/250000)⟩, ⟨589, true, (68669/500000)⟩, ⟨789, true, (67377/500000)⟩, ⟨359, true, (112771/500000)⟩, ⟨179, true, (156083/1000000)⟩, ⟨156, true, (74527/500000)⟩, ⟨146, true, (93097/500000)⟩, ⟨138, true, (134771/1000000)⟩, ⟨347, true, (70749/500000)⟩, ⟨36, true, (103263/500000)⟩, ⟨568, true, (184939/500000)⟩, ⟨127, true, (61711/200000)⟩, ⟨245, true, (77933/250000)⟩, ⟨79, false, (125829/250000)⟩, ⟨124, true, (707811/1000000)⟩, ⟨39, true, (142903/200000)⟩, ⟨237, true, (4613/31250)⟩, ⟨37, true, (22471/100000)⟩, ⟨27, true, (32141/250000)⟩, ⟨457, true, (31433/250000)⟩, ⟨679, true, (32977/250000)⟩, ⟨79, true, (346669/1000000)⟩, ⟨67, true, (10737/100000)⟩, ⟨689, false, (2973/5000)⟩, ⟨467, true, (107961/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨129, false, (115398261203/250000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨13, false, (81007384227/125000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 21, 23, 26, 28, 32, 35, 37, 38, 39, 42, 44, 47, 49, 50, 51, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [20, 54, 59, 68, 22, 4, 37], ⟨469, true, (104027/500000)⟩⟩, ⟨.polynomial 70, [26, 79, 17], ⟨34, true, (57401/125000)⟩⟩, ⟨.polynomial 34, [19, 50, 76], ⟨369, false, (1043/2000)⟩⟩, ⟨.polynomial 35, [10, 79, 17], ⟨14, true, (51183/125000)⟩⟩, ⟨.polynomial 71, [11, 78, 3], ⟨49, true, (107831/250000)⟩⟩, ⟨.polynomial 37, [82, 79, 9], ⟨59, true, (184549/500000)⟩⟩, ⟨.polynomial 72, [8, 35, 49], ⟨789, false, (338273/1000000)⟩⟩, ⟨.polynomial 40, [15, 77, 69], ⟨123, true, (93623/250000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (93623/250000)⟩, ⟨789, false, (338273/1000000)⟩, ⟨59, true, (184549/500000)⟩, ⟨49, true, (107831/250000)⟩, ⟨14, true, (51183/125000)⟩, ⟨369, false, (1043/2000)⟩, ⟨34, true, (57401/125000)⟩, ⟨469, true, (104027/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [32, 14, 68], ⟨239, true, (409047/1000000)⟩⟩, ⟨.polynomial 44, [70, 69, 21], ⟨139, true, (342083/1000000)⟩⟩, ⟨.polynomial 45, [10, 70, 38], ⟨369, true, (334943/1000000)⟩⟩, ⟨.polynomial 46, [43, 12, 64], ⟨468, true, (345739/1000000)⟩⟩, ⟨.polynomial 48, [31, 48], ⟨279, true, (16933/100000)⟩⟩, ⟨.polynomial 49, [1, 44], ⟨489, true, (9049/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [66, 82, 88, 96, 19, 34, 71], ⟨456, true, (15811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [63, 4, 89, 32, 10, 79], ⟨469, true, (213313/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (213313/1000000)⟩, ⟨456, true, (15811/100000)⟩, ⟨489, true, (9049/62500)⟩, ⟨279, true, (16933/100000)⟩, ⟨468, true, (345739/1000000)⟩, ⟨369, true, (334943/1000000)⟩, ⟨139, true, (342083/1000000)⟩, ⟨239, true, (409047/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [64, 76, 45, 41, 97, 55], ⟨279, false, (1271/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,4, false⟩, [65, 77, 46, 42, 15, 81], ⟨347, true, (35567/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [66, 78, 47, 43, 98, 29], ⟨357, true, (138687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [66, 20, 21, 97, 96, 4, 37], ⟨567, true, (144001/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 33, 96, 97, 46, 91, 39], ⟨267, true, (132113/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 34, 97, 98, 99, 48, 24], ⟨467, true, (28317/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [43, 50, 96, 52, 65, 15], ⟨689, false, (293061/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 33, 52, 25, 106, 96, 14], ⟨237, true, (160209/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (160209/1000000)⟩, ⟨689, false, (293061/500000)⟩, ⟨467, true, (28317/250000)⟩, ⟨267, true, (132113/1000000)⟩, ⟨567, true, (144001/1000000)⟩, ⟨357, true, (138687/1000000)⟩, ⟨347, true, (35567/250000)⟩, ⟨279, false, (1271/3125)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [65, 5, 95, 0, 106, 41, 101], ⟨67, true, (53883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [66, 6, 96, 1, 106, 48, 19], ⟨79, true, (177917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [67, 7, 97, 2, 95, 16, 82], ⟨179, true, (6459/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [68, 8, 98, 3, 95, 16, 31], ⟨679, true, (144657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [67, 88, 15, 4, 48, 95, 85], ⟨457, true, (64571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 32, 48, 101, 102, 94, 44], ⟨378, true, (97459/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [27, 2, 90, 30, 113, 112, 111], ⟨27, true, (26449/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [28, 3, 91, 31, 96, 19, 17], ⟨478, true, (148997/1000000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (148997/1000000)⟩, ⟨27, true, (26449/200000)⟩, ⟨378, true, (97459/1000000)⟩, ⟨457, true, (64571/500000)⟩, ⟨679, true, (144657/1000000)⟩, ⟨179, true, (6459/40000)⟩, ⟨79, true, (177917/500000)⟩, ⟨67, true, (53883/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨478, true, (148997/1000000)⟩, ⟨27, true, (26449/200000)⟩, ⟨378, true, (97459/1000000)⟩, ⟨457, true, (64571/500000)⟩, ⟨679, true, (144657/1000000)⟩, ⟨179, true, (6459/40000)⟩, ⟨79, true, (177917/500000)⟩, ⟨67, true, (53883/500000)⟩, ⟨689, false, (293061/500000)⟩, ⟨467, true, (28317/250000)⟩, ⟨267, true, (132113/1000000)⟩, ⟨567, true, (144001/1000000)⟩, ⟨357, true, (138687/1000000)⟩, ⟨347, true, (35567/250000)⟩, ⟨279, false, (1271/3125)⟩, ⟨469, true, (213313/1000000)⟩, ⟨489, true, (9049/62500)⟩, ⟨279, true, (16933/100000)⟩, ⟨239, true, (409047/1000000)⟩, ⟨123, true, (93623/250000)⟩, ⟨59, true, (184549/500000)⟩, ⟨14, true, (51183/125000)⟩, ⟨369, false, (1043/2000)⟩, ⟨367, true, (22007/200000)⟩, ⟨78, true, (92499/500000)⟩, ⟨46, true, (13027/100000)⟩, ⟨236, true, (47123/250000)⟩, ⟨589, true, (68669/500000)⟩, ⟨789, true, (67377/500000)⟩, ⟨36, true, (103263/500000)⟩, ⟨568, true, (184939/500000)⟩, ⟨39, true, (142903/200000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨13, false, (81007384227/125000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 24, 26, 28, 29, 32, 34, 39, 40, 41, 42, 49, 50, 55, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [22, 4, 57, 23, 32, 30, 27], ⟨578, true, (153567/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 29, 5, 52, 30, 76, 32], ⟨37, true, (232137/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 30, 6, 53, 28, 71, 20], ⟨237, true, (165101/1000000)⟩⟩, ⟨.polynomial 50, [10, 26], ⟨39, true, (724651/1000000)⟩⟩, ⟨.polynomial 51, [11, 55], ⟨89, true, (22113/31250)⟩⟩, ⟨.polynomial 52, [14, 57], ⟨124, true, (356559/500000)⟩⟩, ⟨.polynomial 74, [7, 80, 74], ⟨24, true, (63649/200000)⟩⟩, ⟨.polynomial 53, [5, 81, 20], ⟨34, true, (93481/200000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (93481/200000)⟩, ⟨24, true, (63649/200000)⟩, ⟨124, true, (356559/500000)⟩, ⟨89, true, (22113/31250)⟩, ⟨39, true, (724651/1000000)⟩, ⟨237, true, (165101/1000000)⟩, ⟨37, true, (232137/1000000)⟩, ⟨578, true, (153567/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 1, [54, 14, 65], ⟨37, false, (11631/31250)⟩⟩, ⟨.polynomial 1, [55, 7, 66], ⟨79, false, (495889/1000000)⟩⟩, ⟨.polynomial 55, [35, 80, 25], ⟨49, true, (436583/1000000)⟩⟩, ⟨.polynomial 56, [83, 18, 63], ⟨17, true, (146883/500000)⟩⟩, ⟨.polynomial 75, [9, 29, 69], ⟨239, true, (427431/1000000)⟩⟩, ⟨.polynomial 57, [81, 80, 16], ⟨245, true, (157571/500000)⟩⟩, ⟨.polynomial 59, [80, 24, 66], ⟨127, true, (318113/1000000)⟩⟩, ⟨.polynomial 76, [27, 38, 26], ⟨356, true, (392723/1000000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (392723/1000000)⟩, ⟨127, true, (318113/1000000)⟩, ⟨245, true, (157571/500000)⟩, ⟨239, true, (427431/1000000)⟩, ⟨17, true, (146883/500000)⟩, ⟨49, true, (436583/1000000)⟩, ⟨79, false, (495889/1000000)⟩, ⟨37, false, (11631/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [74, 73, 21], ⟨139, true, (13899/40000)⟩⟩, ⟨.polynomial 77, [40, 74, 21], ⟨369, true, (86923/250000)⟩⟩, ⟨.polynomial 61, [27, 18, 69], ⟨468, true, (71053/200000)⟩⟩, ⟨.polynomial 62, [30, 18, 70], ⟨568, true, (48821/125000)⟩⟩, ⟨.polynomial 4, [99, 40, 97, 96, 66], ⟨25, true, (272683/1000000)⟩⟩, ⟨.polynomial 5, [97, 91, 17, 94, 63], ⟨36, true, (52007/250000)⟩⟩, ⟨.polynomial 63, [29, 17, 92, 46, 12], ⟨68, true, (188473/1000000)⟩⟩, ⟨.polynomial 64, [15, 80, 21, 84, 69], ⟨347, true, (146179/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (146179/1000000)⟩, ⟨68, true, (188473/1000000)⟩, ⟨36, true, (52007/250000)⟩, ⟨25, true, (272683/1000000)⟩, ⟨568, true, (48821/125000)⟩, ⟨468, true, (71053/200000)⟩, ⟨369, true, (86923/250000)⟩, ⟨139, true, (13899/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 8, [99, 85, 20, 86, 73], ⟨389, true, (65291/500000)⟩⟩, ⟨.polynomial 65, [44, 87, 94, 88, 65], ⟨138, true, (17053/125000)⟩⟩, ⟨.polynomial 12, [20, 85, 92, 89, 64], ⟨146, true, (93493/500000)⟩⟩, ⟨.polynomial 78, [93, 9, 92, 86, 60], ⟨169, true, (46909/500000)⟩⟩, ⟨.polynomial 16, [16, 85, 34, 86, 19], ⟨179, true, (40579/250000)⟩⟩, ⟨.polynomial 79, [53, 86, 35, 31, 20], ⟨789, true, (139401/1000000)⟩⟩, ⟨.polynomial 18, [26, 84, 50, 91, 74], ⟨359, true, (29249/125000)⟩⟩, ⟨.polynomial 80, [20, 13, 101, 92, 77], ⟨469, true, (111119/500000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (111119/500000)⟩, ⟨359, true, (29249/125000)⟩, ⟨789, true, (139401/1000000)⟩, ⟨179, true, (40579/250000)⟩, ⟨169, true, (46909/500000)⟩, ⟨146, true, (93493/500000)⟩, ⟨138, true, (17053/125000)⟩, ⟨389, true, (65291/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [52, 48, 27, 86, 76], ⟨589, true, (147553/1000000)⟩⟩, ⟨.polynomial 20, [52, 106, 92, 12, 99, 109, 76], ⟨236, true, (190371/1000000)⟩⟩, ⟨.polynomial 22, [20, 106, 90, 112, 28, 107, 69], ⟨46, true, (131259/1000000)⟩⟩, ⟨.polynomial 81, [95, 105, 94, 55, 19, 106, 81], ⟨156, true, (30581/200000)⟩⟩, ⟨.polynomial 67, [5, 37, 56, 33, 32, 103, 84], ⟨279, true, (182129/1000000)⟩⟩, ⟨.polynomial 68, [91, 38, 57, 105, 26, 104, 51], ⟨45, true, (3351/15625)⟩⟩, ⟨.polynomial 23, [111, 21, 108, 98, 58, 97, 85], ⟨569, true, (187221/1000000)⟩⟩, ⟨.polynomial 25, [60, 96, 27, 100, 113, 22, 85], ⟨147, true, (12733/62500)⟩⟩]
def state22 : List Endpoint := [⟨147, true, (12733/62500)⟩, ⟨569, true, (187221/1000000)⟩, ⟨45, true, (3351/15625)⟩, ⟨279, true, (182129/1000000)⟩, ⟨156, true, (30581/200000)⟩, ⟨46, true, (131259/1000000)⟩, ⟨236, true, (190371/1000000)⟩, ⟨589, true, (147553/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨147, true, (12733/62500)⟩, ⟨569, true, (187221/1000000)⟩, ⟨45, true, (3351/15625)⟩, ⟨279, true, (182129/1000000)⟩, ⟨156, true, (30581/200000)⟩, ⟨46, true, (131259/1000000)⟩, ⟨236, true, (190371/1000000)⟩, ⟨589, true, (147553/1000000)⟩, ⟨469, true, (111119/500000)⟩, ⟨359, true, (29249/125000)⟩, ⟨789, true, (139401/1000000)⟩, ⟨179, true, (40579/250000)⟩, ⟨169, true, (46909/500000)⟩, ⟨146, true, (93493/500000)⟩, ⟨138, true, (17053/125000)⟩, ⟨389, true, (65291/500000)⟩, ⟨347, true, (146179/1000000)⟩, ⟨68, true, (188473/1000000)⟩, ⟨36, true, (52007/250000)⟩, ⟨568, true, (48821/125000)⟩, ⟨468, true, (71053/200000)⟩, ⟨356, true, (392723/1000000)⟩, ⟨127, true, (318113/1000000)⟩, ⟨245, true, (157571/500000)⟩, ⟨239, true, (427431/1000000)⟩, ⟨79, false, (495889/1000000)⟩, ⟨24, true, (63649/200000)⟩, ⟨124, true, (356559/500000)⟩, ⟨39, true, (724651/1000000)⟩, ⟨237, true, (165101/1000000)⟩, ⟨37, true, (232137/1000000)⟩, ⟨27, true, (26449/200000)⟩, ⟨457, true, (64571/500000)⟩, ⟨679, true, (144657/1000000)⟩, ⟨79, true, (177917/500000)⟩, ⟨67, true, (53883/500000)⟩, ⟨689, false, (293061/500000)⟩, ⟨467, true, (28317/250000)⟩, ⟨369, false, (1043/2000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨345, true, (125483/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 30, 33, 34, 36, 37, 38, 41, 43, 44, 46, 47, 48, 49, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [35, 15, 57, 28, 17, 63, 38], ⟨78, true, (189823/1000000)⟩⟩, ⟨.polynomial 28, [38, 16, 58, 68, 21, 64, 39], ⟨478, true, (75261/500000)⟩⟩, ⟨.polynomial 82, [86, 3, 26, 80, 84, 23, 55], ⟨256, true, (101539/500000)⟩⟩, ⟨.polynomial 30, [83, 36, 18, 38, 31, 60, 51], ⟨367, true, (11303/100000)⟩⟩, ⟨.polynomial 70, [34, 83, 20], ⟨34, true, (117829/250000)⟩⟩, ⟨.polynomial 34, [23, 58, 81], ⟨369, false, (259999/500000)⟩⟩, ⟨.polynomial 35, [11, 83, 19], ⟨14, true, (82249/200000)⟩⟩, ⟨.polynomial 71, [12, 83, 15], ⟨49, true, (446497/1000000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (446497/1000000)⟩, ⟨14, true, (82249/200000)⟩, ⟨369, false, (259999/500000)⟩, ⟨34, true, (117829/250000)⟩, ⟨367, true, (11303/100000)⟩, ⟨256, true, (101539/500000)⟩, ⟨478, true, (75261/500000)⟩, ⟨78, true, (189823/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [86, 84, 9], ⟨59, true, (373221/1000000)⟩⟩, ⟨.polynomial 72, [8, 43, 57], ⟨789, false, (324283/1000000)⟩⟩, ⟨.polynomial 40, [16, 82, 75], ⟨123, true, (376371/1000000)⟩⟩, ⟨.polynomial 73, [40, 14, 74], ⟨239, true, (44023/100000)⟩⟩, ⟨.polynomial 42, [9, 84, 16], ⟨125, true, (448983/1000000)⟩⟩, ⟨.polynomial 83, [85, 84, 25], ⟨129, true, (139909/500000)⟩⟩, ⟨.polynomial 44, [78, 77, 25], ⟨139, true, (87079/250000)⟩⟩, ⟨.polynomial 45, [11, 78, 48], ⟨369, true, (350687/1000000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (350687/1000000)⟩, ⟨139, true, (87079/250000)⟩, ⟨129, true, (139909/500000)⟩, ⟨125, true, (448983/1000000)⟩, ⟨239, true, (44023/100000)⟩, ⟨123, true, (376371/1000000)⟩, ⟨789, false, (324283/1000000)⟩, ⟨59, true, (373221/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [53, 14, 73], ⟨468, true, (35679/100000)⟩⟩, ⟨.polynomial 49, [0, 53], ⟨489, true, (152369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [74, 89, 94, 101, 20, 41, 78], ⟨456, true, (163163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [72, 3, 95, 37, 99, 67], ⟨68, false, (193307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [73, 4, 96, 38, 12, 87], ⟨469, true, (45613/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [74, 84, 55, 51, 103, 65], ⟨279, false, (100063/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,4, false⟩, [75, 85, 56, 52, 17, 89], ⟨347, true, (73311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [76, 86, 57, 53, 104, 32], ⟨357, true, (143117/1000000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (143117/1000000)⟩, ⟨347, true, (73311/500000)⟩, ⟨279, false, (100063/250000)⟩, ⟨469, true, (45613/200000)⟩, ⟨68, false, (193307/500000)⟩, ⟨456, true, (163163/1000000)⟩, ⟨489, true, (152369/1000000)⟩, ⟨468, true, (35679/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [76, 22, 23, 103, 102, 5, 43], ⟨567, true, (37079/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 29, 102, 103, 51, 48, 52], ⟨246, true, (74597/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [76, 30, 103, 104, 57, 99, 48], ⟨267, true, (33641/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [77, 31, 104, 105, 106, 59, 27], ⟨467, true, (28519/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [53, 61, 104, 63, 76, 18], ⟨689, false, (578553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 39, 63, 28, 113, 104, 17], ⟨237, true, (84383/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [76, 6, 103, 0, 113, 48, 108], ⟨67, true, (107961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [77, 7, 104, 1, 113, 59, 22], ⟨79, true, (89801/250000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (89801/250000)⟩, ⟨67, true, (107961/1000000)⟩, ⟨237, true, (84383/500000)⟩, ⟨689, false, (578553/1000000)⟩, ⟨467, true, (28519/250000)⟩, ⟨267, true, (33641/250000)⟩, ⟨246, true, (74597/200000)⟩, ⟨567, true, (37079/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [78, 8, 105, 2, 18, 17, 91], ⟨179, true, (81801/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [79, 9, 106, 3, 104, 17, 34], ⟨679, true, (37189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [79, 99, 106, 40, 21, 100], ⟨156, true, (30969/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [79, 98, 38, 5, 58, 105, 95], ⟨457, true, (130167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 49, 108, 10, 111, 104, 50], ⟨368, true, (13949/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 37, 59, 111, 112, 105, 51], ⟨378, true, (19527/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [32, 4, 101, 34, 122, 121, 120], ⟨27, true, (13343/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [33, 5, 102, 35, 107, 22, 21], ⟨478, true, (76541/500000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (76541/500000)⟩, ⟨27, true, (13343/100000)⟩, ⟨378, true, (19527/200000)⟩, ⟨368, true, (13949/125000)⟩, ⟨457, true, (130167/1000000)⟩, ⟨156, true, (30969/200000)⟩, ⟨679, true, (37189/250000)⟩, ⟨179, true, (81801/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨478, true, (76541/500000)⟩, ⟨27, true, (13343/100000)⟩, ⟨378, true, (19527/200000)⟩, ⟨368, true, (13949/125000)⟩, ⟨457, true, (130167/1000000)⟩, ⟨156, true, (30969/200000)⟩, ⟨679, true, (37189/250000)⟩, ⟨179, true, (81801/500000)⟩, ⟨79, true, (89801/250000)⟩, ⟨67, true, (107961/1000000)⟩, ⟨689, false, (578553/1000000)⟩, ⟨467, true, (28519/250000)⟩, ⟨267, true, (33641/250000)⟩, ⟨567, true, (37079/250000)⟩, ⟨357, true, (143117/1000000)⟩, ⟨347, true, (73311/500000)⟩, ⟨279, false, (100063/250000)⟩, ⟨469, true, (45613/200000)⟩, ⟨68, false, (193307/500000)⟩, ⟨489, true, (152369/1000000)⟩, ⟨239, true, (44023/100000)⟩, ⟨123, true, (376371/1000000)⟩, ⟨59, true, (373221/1000000)⟩, ⟨14, true, (82249/200000)⟩, ⟨369, false, (259999/500000)⟩, ⟨367, true, (11303/100000)⟩, ⟨256, true, (101539/500000)⟩, ⟨78, true, (189823/1000000)⟩, ⟨279, true, (182129/1000000)⟩, ⟨46, true, (131259/1000000)⟩, ⟨236, true, (190371/1000000)⟩, ⟨589, true, (147553/1000000)⟩, ⟨359, true, (29249/125000)⟩, ⟨789, true, (139401/1000000)⟩, ⟨36, true, (52007/250000)⟩, ⟨568, true, (48821/125000)⟩, ⟨39, true, (724651/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 28, 29, 31, 33, 34, 36, 37, 39, 43, 45, 46, 47, 49, 50, 58, 59, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [24, 6, 61, 25, 37, 35, 31], ⟨578, true, (39973/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 34, 7, 56, 35, 78, 37], ⟨37, true, (236363/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 35, 8, 57, 32, 74, 22], ⟨237, true, (172277/1000000)⟩⟩, ⟨.polynomial 50, [12, 28], ⟨39, true, (727841/1000000)⟩⟩, ⟨.polynomial 51, [13, 59], ⟨89, true, (707811/1000000)⟩⟩, ⟨.polynomial 52, [16, 61], ⟨124, true, (356963/500000)⟩⟩, ⟨.polynomial 74, [7, 82, 77], ⟨24, true, (31943/100000)⟩⟩, ⟨.polynomial 53, [5, 83, 22], ⟨34, true, (95197/200000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (95197/200000)⟩, ⟨24, true, (31943/100000)⟩, ⟨124, true, (356963/500000)⟩, ⟨89, true, (707811/1000000)⟩, ⟨39, true, (727841/1000000)⟩, ⟨237, true, (172277/1000000)⟩, ⟨37, true, (236363/1000000)⟩, ⟨578, true, (39973/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 1, [59, 16, 69], ⟨37, false, (184411/500000)⟩⟩, ⟨.polynomial 1, [60, 7, 70], ⟨79, false, (491663/1000000)⟩⟩, ⟨.polynomial 55, [39, 83, 27], ⟨49, true, (113081/250000)⟩⟩, ⟨.polynomial 56, [85, 20, 67], ⟨17, true, (293961/1000000)⟩⟩, ⟨.polynomial 75, [9, 40, 73], ⟨239, true, (223703/500000)⟩⟩, ⟨.polynomial 57, [84, 83, 17], ⟨245, true, (316167/1000000)⟩⟩, ⟨.polynomial 58, [40, 83, 19], ⟨125, true, (450923/1000000)⟩⟩, ⟨.polynomial 59, [84, 27, 71], ⟨127, true, (80141/250000)⟩⟩]
def state29 : List Endpoint := [⟨127, true, (80141/250000)⟩, ⟨125, true, (450923/1000000)⟩, ⟨245, true, (316167/1000000)⟩, ⟨239, true, (223703/500000)⟩, ⟨17, true, (293961/1000000)⟩, ⟨49, true, (113081/250000)⟩, ⟨79, false, (491663/1000000)⟩, ⟨37, false, (184411/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 76, [30, 41, 29], ⟨356, true, (404463/1000000)⟩⟩, ⟨.polynomial 60, [79, 78, 24], ⟨139, true, (174801/500000)⟩⟩, ⟨.polynomial 77, [43, 79, 24], ⟨369, true, (177393/500000)⟩⟩, ⟨.polynomial 61, [30, 19, 74], ⟨468, true, (180079/500000)⟩⟩, ⟨.polynomial 62, [33, 19, 75], ⟨568, true, (50151/125000)⟩⟩, ⟨.polynomial 84, [76, 27, 54], ⟨689, true, (381157/1000000)⟩⟩, ⟨.polynomial 5, [100, 95, 18, 97, 69], ⟨36, true, (417/2000)⟩⟩, ⟨.polynomial 63, [32, 18, 96, 50, 13], ⟨68, true, (191329/1000000)⟩⟩]
def state30 : List Endpoint := [⟨68, true, (191329/1000000)⟩, ⟨36, true, (417/2000)⟩, ⟨689, true, (381157/1000000)⟩, ⟨568, true, (50151/125000)⟩, ⟨468, true, (180079/500000)⟩, ⟨369, true, (177393/500000)⟩, ⟨139, true, (174801/500000)⟩, ⟨356, true, (404463/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [16, 85, 22, 89, 75], ⟨347, true, (9303/62500)⟩⟩, ⟨.polynomial 8, [102, 90, 21, 91, 78], ⟨389, true, (130949/1000000)⟩⟩, ⟨.polynomial 85, [104, 87, 24, 58, 77], ⟨357, true, (144321/1000000)⟩⟩, ⟨.polynomial 65, [48, 93, 99, 94, 72], ⟨138, true, (27341/200000)⟩⟩, ⟨.polynomial 12, [22, 91, 97, 95, 71], ⟨146, true, (187107/1000000)⟩⟩, ⟨.polynomial 13, [14, 92, 98, 93, 72], ⟨156, true, (77567/500000)⟩⟩, ⟨.polynomial 86, [105, 8, 103, 9, 48], ⟨569, true, (188197/1000000)⟩⟩, ⟨.polynomial 16, [19, 92, 39, 93, 22], ⟨179, true, (82349/500000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (82349/500000)⟩, ⟨569, true, (188197/1000000)⟩, ⟨156, true, (77567/500000)⟩, ⟨146, true, (187107/1000000)⟩, ⟨138, true, (27341/200000)⟩, ⟨357, true, (144321/1000000)⟩, ⟨389, true, (130949/1000000)⟩, ⟨347, true, (9303/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 79, [59, 93, 40, 34, 23], ⟨789, true, (142953/1000000)⟩⟩, ⟨.polynomial 18, [29, 91, 55, 98, 82], ⟨359, true, (236041/1000000)⟩⟩, ⟨.polynomial 80, [23, 15, 107, 99, 85], ⟨469, true, (232813/1000000)⟩⟩, ⟨.polynomial 19, [57, 54, 30, 93, 84], ⟨589, true, (151817/1000000)⟩⟩, ⟨.polynomial 22, [22, 110, 96, 116, 30, 111, 76], ⟨46, true, (131467/1000000)⟩⟩, ⟨.polynomial 67, [3, 38, 59, 34, 33, 107, 89], ⟨279, true, (186939/1000000)⟩⟩, ⟨.polynomial 68, [96, 39, 60, 109, 27, 108, 54], ⟨45, true, (222821/1000000)⟩⟩, ⟨.polynomial 25, [62, 100, 27, 104, 115, 21, 90], ⟨147, true, (204249/1000000)⟩⟩]
def state32 : List Endpoint := [⟨147, true, (204249/1000000)⟩, ⟨45, true, (222821/1000000)⟩, ⟨279, true, (186939/1000000)⟩, ⟨46, true, (131467/1000000)⟩, ⟨589, true, (151817/1000000)⟩, ⟨469, true, (232813/1000000)⟩, ⟨359, true, (236041/1000000)⟩, ⟨789, true, (142953/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨147, true, (204249/1000000)⟩, ⟨45, true, (222821/1000000)⟩, ⟨279, true, (186939/1000000)⟩, ⟨46, true, (131467/1000000)⟩, ⟨589, true, (151817/1000000)⟩, ⟨469, true, (232813/1000000)⟩, ⟨359, true, (236041/1000000)⟩, ⟨789, true, (142953/1000000)⟩, ⟨179, true, (82349/500000)⟩, ⟨569, true, (188197/1000000)⟩, ⟨156, true, (77567/500000)⟩, ⟨146, true, (187107/1000000)⟩, ⟨138, true, (27341/200000)⟩, ⟨357, true, (144321/1000000)⟩, ⟨389, true, (130949/1000000)⟩, ⟨347, true, (9303/62500)⟩, ⟨68, true, (191329/1000000)⟩, ⟨36, true, (417/2000)⟩, ⟨568, true, (50151/125000)⟩, ⟨468, true, (180079/500000)⟩, ⟨356, true, (404463/1000000)⟩, ⟨127, true, (80141/250000)⟩, ⟨245, true, (316167/1000000)⟩, ⟨239, true, (223703/500000)⟩, ⟨79, false, (491663/1000000)⟩, ⟨24, true, (31943/100000)⟩, ⟨124, true, (356963/500000)⟩, ⟨39, true, (727841/1000000)⟩, ⟨237, true, (172277/1000000)⟩, ⟨37, true, (236363/1000000)⟩, ⟨478, true, (76541/500000)⟩, ⟨27, true, (13343/100000)⟩, ⟨378, true, (19527/200000)⟩, ⟨368, true, (13949/125000)⟩, ⟨457, true, (130167/1000000)⟩, ⟨679, true, (37189/250000)⟩, ⟨79, true, (89801/250000)⟩, ⟨67, true, (107961/1000000)⟩, ⟨689, false, (578553/1000000)⟩, ⟨59, true, (373221/1000000)⟩, ⟨369, false, (259999/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 26, 27, 30, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 46, 48, 49, 50, 62, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [37, 14, 59, 27, 16, 65, 40], ⟨78, true, (95789/500000)⟩⟩, ⟨.polynomial 87, [7, 81, 40, 16, 28, 35, 57], ⟨479, true, (196961/1000000)⟩⟩, ⟨.polynomial 82, [87, 11, 25, 81, 85, 22, 57], ⟨256, true, (1309/6250)⟩⟩, ⟨.polynomial 30, [84, 38, 17, 40, 30, 62, 53], ⟨367, true, (22799/200000)⟩⟩, ⟨.polynomial 88, [2, 37, 69, 23, 73, 63, 42], ⟨347, true, (14889/100000)⟩⟩, ⟨.polynomial 89, [90, 12, 28, 4, 88, 37, 60], ⟨278, true, (19221/125000)⟩⟩, ⟨.polynomial 70, [35, 86, 1], ⟨34, true, (478253/1000000)⟩⟩, ⟨.polynomial 34, [24, 62, 84], ⟨369, false, (259763/500000)⟩⟩]
def state33 : List Endpoint := [⟨369, false, (259763/500000)⟩, ⟨34, true, (478253/1000000)⟩, ⟨278, true, (19221/125000)⟩, ⟨347, true, (14889/100000)⟩, ⟨367, true, (22799/200000)⟩, ⟨256, true, (1309/6250)⟩, ⟨479, true, (196961/1000000)⟩, ⟨78, true, (95789/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [11, 86, 19], ⟨14, true, (205787/500000)⟩⟩, ⟨.polynomial 71, [12, 86, 14], ⟨49, true, (1429/3125)⟩⟩, ⟨.polynomial 37, [89, 87, 19], ⟨59, true, (374197/1000000)⟩⟩, ⟨.polynomial 72, [10, 47, 61], ⟨789, false, (159579/500000)⟩⟩, ⟨.polynomial 90, [40, 86, 25], ⟨235, true, (204799/500000)⟩⟩, ⟨.polynomial 73, [41, 15, 78], ⟨239, true, (56527/125000)⟩⟩, ⟨.polynomial 42, [11, 87, 24], ⟨125, true, (228787/500000)⟩⟩, ⟨.polynomial 44, [81, 80, 23], ⟨139, true, (175349/500000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (175349/500000)⟩, ⟨125, true, (228787/500000)⟩, ⟨239, true, (56527/125000)⟩, ⟨235, true, (204799/500000)⟩, ⟨789, false, (159579/500000)⟩, ⟨59, true, (374197/1000000)⟩, ⟨49, true, (1429/3125)⟩, ⟨14, true, (205787/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [12, 81, 51], ⟨369, true, (355751/1000000)⟩⟩, ⟨.polynomial 49, [36, 55], ⟨489, true, (19559/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [76, 90, 95, 102, 19, 40, 80], ⟨456, true, (165079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [74, 2, 96, 36, 100, 69], ⟨68, false, (5957/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [75, 3, 97, 37, 10, 89], ⟨469, true, (58873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [76, 4, 98, 38, 10, 27], ⟨569, true, (47219/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [77, 87, 58, 51, 105, 68], ⟨279, false, (99143/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,4, false⟩, [78, 88, 59, 52, 16, 92], ⟨347, true, (29821/200000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (29821/200000)⟩, ⟨279, false, (99143/250000)⟩, ⟨569, true, (47219/250000)⟩, ⟨469, true, (58873/250000)⟩, ⟨68, false, (5957/15625)⟩, ⟨456, true, (165079/1000000)⟩, ⟨489, true, (19559/125000)⟩, ⟨369, true, (355751/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [79, 89, 60, 53, 106, 30], ⟨357, true, (144911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [79, 55, 24, 105, 104, 6, 43], ⟨567, true, (150313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [78, 36, 104, 105, 51, 48, 52], ⟨246, true, (93507/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [79, 37, 105, 106, 58, 101, 48], ⟨267, true, (67667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [80, 38, 106, 107, 108, 62, 28], ⟨467, true, (57149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [80, 7, 106, 108, 114, 16, 15], ⟨236, true, (19313/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [54, 65, 107, 67, 80, 18], ⟨689, false, (287367/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [79, 6, 105, 59, 115, 48, 110], ⟨67, true, (54011/500000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (54011/500000)⟩, ⟨689, false, (287367/500000)⟩, ⟨236, true, (19313/100000)⟩, ⟨467, true, (57149/500000)⟩, ⟨267, true, (67667/500000)⟩, ⟨246, true, (93507/250000)⟩, ⟨567, true, (150313/1000000)⟩, ⟨357, true, (144911/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨67, true, (54011/500000)⟩, ⟨689, false, (287367/500000)⟩, ⟨236, true, (19313/100000)⟩, ⟨467, true, (57149/500000)⟩, ⟨267, true, (67667/500000)⟩, ⟨246, true, (93507/250000)⟩, ⟨567, true, (150313/1000000)⟩, ⟨357, true, (144911/1000000)⟩, ⟨347, true, (29821/200000)⟩, ⟨279, false, (99143/250000)⟩, ⟨569, true, (47219/250000)⟩, ⟨469, true, (58873/250000)⟩, ⟨68, false, (5957/15625)⟩, ⟨489, true, (19559/125000)⟩, ⟨369, true, (355751/1000000)⟩, ⟨139, true, (175349/500000)⟩, ⟨125, true, (228787/500000)⟩, ⟨239, true, (56527/125000)⟩, ⟨59, true, (374197/1000000)⟩, ⟨14, true, (205787/500000)⟩, ⟨369, false, (259763/500000)⟩, ⟨278, true, (19221/125000)⟩, ⟨367, true, (22799/200000)⟩, ⟨256, true, (1309/6250)⟩, ⟨78, true, (95789/500000)⟩, ⟨147, true, (204249/1000000)⟩, ⟨279, true, (186939/1000000)⟩, ⟨46, true, (131467/1000000)⟩, ⟨589, true, (151817/1000000)⟩, ⟨359, true, (236041/1000000)⟩, ⟨789, true, (142953/1000000)⟩, ⟨146, true, (187107/1000000)⟩, ⟨138, true, (27341/200000)⟩, ⟨36, true, (417/2000)⟩, ⟨568, true, (50151/125000)⟩, ⟨468, true, (180079/500000)⟩, ⟨127, true, (80141/250000)⟩, ⟨245, true, (316167/1000000)⟩, ⟨39, true, (727841/1000000)⟩, ⟨237, true, (172277/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 26, 28, 29, 31, 32, 34, 35, 36, 38, 39, 43, 44, 49, 50, 51, 53, 54, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [47, 7, 73, 39, 82, 38, 18], ⟨79, true, (360317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [48, 8, 74, 40, 72, 15, 11], ⟨679, true, (37569/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [48, 68, 74, 4, 18, 69], ⟨156, true, (156127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 34, 75, 8, 78, 72, 35], ⟨368, true, (22353/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 29, 40, 78, 79, 73, 36], ⟨378, true, (19533/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [47, 35, 31, 26, 42, 67, 66], ⟨457, true, (6541/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [26, 4, 70, 28, 90, 89, 88], ⟨27, true, (33453/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [27, 5, 71, 29, 76, 42, 20], ⟨478, true, (619/4000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (619/4000)⟩, ⟨27, true, (33453/250000)⟩, ⟨457, true, (6541/50000)⟩, ⟨378, true, (19533/200000)⟩, ⟨368, true, (22353/200000)⟩, ⟨156, true, (156127/1000000)⟩, ⟨679, true, (37569/250000)⟩, ⟨79, true, (360317/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 6, 72, 30, 48, 42, 36], ⟨578, true, (81443/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 39, 7, 67, 42, 89, 47], ⟨37, true, (238357/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 40, 8, 68, 12, 85, 27], ⟨237, true, (176031/1000000)⟩⟩, ⟨.polynomial 50, [11, 33], ⟨39, true, (728867/1000000)⟩⟩, ⟨.polynomial 51, [12, 70], ⟨89, true, (22121/31250)⟩⟩, ⟨.polynomial 52, [16, 72], ⟨124, true, (178537/250000)⟩⟩, ⟨.polynomial 74, [7, 93, 88], ⟨24, true, (79953/250000)⟩⟩, ⟨.polynomial 53, [5, 94, 23], ⟨34, true, (240231/500000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (240231/500000)⟩, ⟨24, true, (79953/250000)⟩, ⟨124, true, (178537/250000)⟩, ⟨89, true, (22121/31250)⟩, ⟨39, true, (728867/1000000)⟩, ⟨237, true, (176031/1000000)⟩, ⟨37, true, (238357/1000000)⟩, ⟨578, true, (81443/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 1, [70, 15, 80], ⟨37, false, (367709/1000000)⟩⟩, ⟨.polynomial 1, [71, 7, 81], ⟨79, false, (489669/1000000)⟩⟩, ⟨.polynomial 55, [45, 94, 29], ⟨49, true, (459959/1000000)⟩⟩, ⟨.polynomial 91, [97, 95, 29], ⟨59, true, (93719/250000)⟩⟩, ⟨.polynomial 56, [97, 20, 79], ⟨17, true, (147011/500000)⟩⟩, ⟨.polynomial 2, [23, 93, 87], ⟨123, true, (37913/100000)⟩⟩, ⟨.polynomial 75, [11, 48, 86], ⟨239, true, (45597/100000)⟩⟩, ⟨.polynomial 57, [97, 96, 17], ⟨245, true, (15841/50000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (15841/50000)⟩, ⟨239, true, (45597/100000)⟩, ⟨123, true, (37913/100000)⟩, ⟨17, true, (147011/500000)⟩, ⟨59, true, (93719/250000)⟩, ⟨49, true, (459959/1000000)⟩, ⟨79, false, (489669/1000000)⟩, ⟨37, false, (367709/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [47, 96, 21], ⟨125, true, (458567/1000000)⟩⟩, ⟨.polynomial 59, [97, 29, 84], ⟨127, true, (160667/500000)⟩⟩, ⟨.polynomial 76, [33, 48, 32], ⟨356, true, (409219/1000000)⟩⟩, ⟨.polynomial 77, [49, 91, 25], ⟨369, true, (357271/1000000)⟩⟩, ⟨.polynomial 61, [31, 20, 86], ⟨468, true, (5657/15625)⟩⟩, ⟨.polynomial 62, [35, 20, 87], ⟨568, true, (406199/1000000)⟩⟩, ⟨.polynomial 84, [88, 28, 60], ⟨689, true, (386229/1000000)⟩⟩, ⟨.polynomial 5, [112, 107, 19, 109, 81], ⟨36, true, (52163/250000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (52163/250000)⟩, ⟨689, true, (386229/1000000)⟩, ⟨568, true, (406199/1000000)⟩, ⟨468, true, (5657/15625)⟩, ⟨369, true, (357271/1000000)⟩, ⟨356, true, (409219/1000000)⟩, ⟨127, true, (160667/500000)⟩, ⟨125, true, (458567/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨36, true, (52163/250000)⟩, ⟨689, true, (386229/1000000)⟩, ⟨568, true, (406199/1000000)⟩, ⟨468, true, (5657/15625)⟩, ⟨369, true, (357271/1000000)⟩, ⟨356, true, (409219/1000000)⟩, ⟨127, true, (160667/500000)⟩, ⟨125, true, (458567/1000000)⟩, ⟨245, true, (15841/50000)⟩, ⟨239, true, (45597/100000)⟩, ⟨123, true, (37913/100000)⟩, ⟨17, true, (147011/500000)⟩, ⟨59, true, (93719/250000)⟩, ⟨49, true, (459959/1000000)⟩, ⟨79, false, (489669/1000000)⟩, ⟨37, false, (367709/1000000)⟩, ⟨34, true, (240231/500000)⟩, ⟨24, true, (79953/250000)⟩, ⟨124, true, (178537/250000)⟩, ⟨89, true, (22121/31250)⟩, ⟨39, true, (728867/1000000)⟩, ⟨237, true, (176031/1000000)⟩, ⟨37, true, (238357/1000000)⟩, ⟨478, true, (619/4000)⟩, ⟨27, true, (33453/250000)⟩, ⟨457, true, (6541/50000)⟩, ⟨378, true, (19533/200000)⟩, ⟨368, true, (22353/200000)⟩, ⟨679, true, (37569/250000)⟩, ⟨79, true, (360317/1000000)⟩, ⟨67, true, (54011/500000)⟩, ⟨689, false, (287367/500000)⟩, ⟨279, false, (99143/250000)⟩, ⟨68, false, (5957/15625)⟩, ⟨489, true, (19559/125000)⟩, ⟨139, true, (175349/500000)⟩, ⟨14, true, (205787/500000)⟩, ⟨369, false, (259763/500000)⟩, ⟨78, true, (95789/500000)⟩, ⟨359, true, (236041/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 41, 44, 45, 47, 51, 52, 56, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [30, 19, 76, 38, 14], ⟨68, true, (192543/1000000)⟩⟩, ⟨.polynomial 64, [17, 65, 23, 69, 55], ⟨347, true, (37539/250000)⟩⟩, ⟨.polynomial 8, [82, 70, 22, 71, 58], ⟨389, true, (65533/500000)⟩⟩, ⟨.polynomial 85, [84, 67, 25, 42, 57], ⟨357, true, (36371/250000)⟩⟩, ⟨.polynomial 65, [14, 73, 79, 74, 52], ⟨138, true, (137117/1000000)⟩⟩, ⟨.polynomial 12, [23, 71, 77, 75, 51], ⟨146, true, (9357/50000)⟩⟩, ⟨.polynomial 13, [13, 72, 78, 73, 52], ⟨156, true, (39069/250000)⟩⟩, ⟨.polynomial 86, [85, 8, 83, 9, 40], ⟨569, true, (193301/1000000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (193301/1000000)⟩, ⟨156, true, (39069/250000)⟩, ⟨146, true, (9357/50000)⟩, ⟨138, true, (137117/1000000)⟩, ⟨357, true, (36371/250000)⟩, ⟨389, true, (65533/500000)⟩, ⟨347, true, (37539/250000)⟩, ⟨68, true, (192543/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [19, 72, 37, 73, 23], ⟨179, true, (165493/1000000)⟩⟩, ⟨.polynomial 79, [47, 73, 38, 35, 24], ⟨789, true, (28831/200000)⟩⟩, ⟨.polynomial 18, [30, 71, 22, 78, 62], ⟨359, true, (118417/500000)⟩⟩, ⟨.polynomial 80, [24, 15, 87, 79, 65], ⟨469, true, (3711/15625)⟩⟩, ⟨.polynomial 19, [24, 46, 31, 73, 64], ⟨589, true, (154039/1000000)⟩⟩, ⟨.polynomial 22, [21, 90, 76, 96, 31, 91, 56], ⟨46, true, (65783/500000)⟩⟩, ⟨.polynomial 67, [3, 38, 26, 35, 34, 87, 69], ⟨279, true, (23651/125000)⟩⟩, ⟨.polynomial 68, [76, 39, 27, 89, 28, 88, 47], ⟨45, true, (227157/1000000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (227157/1000000)⟩, ⟨279, true, (23651/125000)⟩, ⟨46, true, (65783/500000)⟩, ⟨589, true, (154039/1000000)⟩, ⟨469, true, (3711/15625)⟩, ⟨359, true, (118417/500000)⟩, ⟨789, true, (28831/200000)⟩, ⟨179, true, (165493/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [52, 80, 27, 84, 95, 51, 70], ⟨147, true, (40887/200000)⟩⟩, ⟨.polynomial 26, [47, 14, 75, 37, 16, 81, 54], ⟨78, true, (3003/15625)⟩⟩, ⟨.polynomial 87, [7, 97, 30, 16, 38, 43, 73], ⟨479, true, (24823/125000)⟩⟩, ⟨.polynomial 82, [103, 11, 28, 97, 101, 24, 73], ⟨256, true, (42521/200000)⟩⟩, ⟨.polynomial 30, [100, 48, 17, 50, 40, 78, 69], ⟨367, true, (28583/250000)⟩⟩, ⟨.polynomial 88, [2, 48, 85, 24, 89, 79, 52], ⟨347, true, (941/6250)⟩⟩, ⟨.polynomial 89, [106, 12, 31, 4, 104, 48, 76], ⟨278, true, (78127/500000)⟩⟩, ⟨.polynomial 34, [23, 77, 99], ⟨369, false, (259687/500000)⟩⟩]
def state43 : List Endpoint := [⟨369, false, (259687/500000)⟩, ⟨278, true, (78127/500000)⟩, ⟨347, true, (941/6250)⟩, ⟨367, true, (28583/250000)⟩, ⟨256, true, (42521/200000)⟩, ⟨479, true, (24823/125000)⟩, ⟨78, true, (3003/15625)⟩, ⟨147, true, (40887/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [10, 101, 18], ⟨14, true, (205853/500000)⟩⟩, ⟨.polynomial 71, [11, 101, 13], ⟨49, true, (46207/100000)⟩⟩, ⟨.polynomial 37, [104, 102, 18], ⟨59, true, (379301/1000000)⟩⟩, ⟨.polynomial 72, [9, 56, 76], ⟨789, false, (317431/1000000)⟩⟩, ⟨.polynomial 90, [49, 101, 24], ⟨235, true, (82903/200000)⟩⟩, ⟨.polynomial 73, [50, 14, 93], ⟨239, true, (458239/1000000)⟩⟩, ⟨.polynomial 42, [10, 102, 23], ⟨125, true, (461881/1000000)⟩⟩, ⟨.polynomial 44, [96, 95, 22], ⟨139, true, (351493/1000000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (351493/1000000)⟩, ⟨125, true, (461881/1000000)⟩, ⟨239, true, (458239/1000000)⟩, ⟨235, true, (82903/200000)⟩, ⟨789, false, (317431/1000000)⟩, ⟨59, true, (379301/1000000)⟩, ⟨49, true, (46207/100000)⟩, ⟨14, true, (205853/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [11, 96, 60], ⟨369, true, (44701/125000)⟩⟩, ⟨.polynomial 49, [36, 64], ⟨489, true, (39661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [91, 105, 110, 117, 18, 42, 95], ⟨456, true, (83049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [89, 2, 111, 35, 115, 84], ⟨68, false, (4741/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [90, 3, 112, 36, 10, 104], ⟨469, true, (59653/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [91, 101, 66, 59, 92, 10], ⟨57, false, (82291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [92, 102, 67, 60, 120, 83], ⟨279, false, (78967/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [93, 103, 68, 61, 120, 28], ⟨357, true, (72857/500000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (72857/500000)⟩, ⟨279, false, (78967/200000)⟩, ⟨57, false, (82291/200000)⟩, ⟨469, true, (59653/250000)⟩, ⟨68, false, (4741/12500)⟩, ⟨456, true, (83049/500000)⟩, ⟨489, true, (39661/250000)⟩, ⟨369, true, (44701/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨357, true, (72857/500000)⟩, ⟨279, false, (78967/200000)⟩, ⟨57, false, (82291/200000)⟩, ⟨469, true, (59653/250000)⟩, ⟨68, false, (4741/12500)⟩, ⟨456, true, (83049/500000)⟩, ⟨489, true, (39661/250000)⟩, ⟨369, true, (44701/125000)⟩, ⟨139, true, (351493/1000000)⟩, ⟨125, true, (461881/1000000)⟩, ⟨239, true, (458239/1000000)⟩, ⟨235, true, (82903/200000)⟩, ⟨789, false, (317431/1000000)⟩, ⟨59, true, (379301/1000000)⟩, ⟨14, true, (205853/500000)⟩, ⟨369, false, (259687/500000)⟩, ⟨278, true, (78127/500000)⟩, ⟨347, true, (941/6250)⟩, ⟨367, true, (28583/250000)⟩, ⟨256, true, (42521/200000)⟩, ⟨78, true, (3003/15625)⟩, ⟨147, true, (40887/200000)⟩, ⟨279, true, (23651/125000)⟩, ⟨46, true, (65783/500000)⟩, ⟨589, true, (154039/1000000)⟩, ⟨359, true, (118417/500000)⟩, ⟨789, true, (28831/200000)⟩, ⟨569, true, (193301/1000000)⟩, ⟨156, true, (39069/250000)⟩, ⟨146, true, (9357/50000)⟩, ⟨138, true, (137117/1000000)⟩, ⟨36, true, (52163/250000)⟩, ⟨568, true, (406199/1000000)⟩, ⟨468, true, (5657/15625)⟩, ⟨127, true, (160667/500000)⟩, ⟨245, true, (15841/50000)⟩, ⟨79, false, (489669/1000000)⟩, ⟨24, true, (79953/250000)⟩, ⟨124, true, (178537/250000)⟩, ⟨39, true, (728867/1000000)⟩, ⟨237, true, (176031/1000000)⟩, ⟨478, true, (619/4000)⟩, ⟨27, true, (33453/250000)⟩, ⟨457, true, (6541/50000)⟩, ⟨679, true, (37569/250000)⟩, ⟨67, true, (54011/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 40, 42, 43, 46, 48, 54, 57, 58, 60, 61, 63, 64, 65, 68, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [59, 41, 20, 85, 84, 5, 32], ⟨567, true, (151263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 29, 84, 85, 38, 36, 39], ⟨246, true, (2341/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 30, 85, 86, 44, 81, 36], ⟨267, true, (16951/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [60, 31, 86, 87, 88, 46, 24], ⟨467, true, (57209/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 31, 86, 88, 94, 15, 14], ⟨236, true, (194751/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [41, 49, 87, 50, 60, 17], ⟨689, false, (114619/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [59, 6, 85, 46, 95, 37, 90], ⟨67, true, (54021/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [60, 7, 86, 47, 95, 46, 20], ⟨79, true, (362207/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (362207/1000000)⟩, ⟨67, true, (54021/500000)⟩, ⟨689, false, (114619/200000)⟩, ⟨236, true, (194751/1000000)⟩, ⟨467, true, (57209/500000)⟩, ⟨267, true, (16951/125000)⟩, ⟨246, true, (2341/6250)⟩, ⟨567, true, (151263/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [61, 8, 87, 48, 85, 15, 35], ⟨679, true, (15211/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [61, 81, 87, 4, 18, 82], ⟨156, true, (15677/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 39, 88, 8, 91, 85, 40], ⟨368, true, (111969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 32, 45, 91, 92, 86, 41], ⟨378, true, (97709/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 38, 34, 28, 47, 80, 79], ⟨457, true, (131249/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [28, 4, 83, 31, 103, 102, 101], ⟨27, true, (16743/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [29, 5, 84, 32, 89, 47, 20], ⟨478, true, (77813/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [30, 6, 85, 33, 61, 47, 39], ⟨578, true, (6573/40000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (6573/40000)⟩, ⟨478, true, (77813/500000)⟩, ⟨27, true, (16743/125000)⟩, ⟨457, true, (131249/1000000)⟩, ⟨378, true, (97709/1000000)⟩, ⟨368, true, (111969/1000000)⟩, ⟨156, true, (15677/100000)⟩, ⟨679, true, (15211/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 42, 7, 80, 47, 102, 55], ⟨37, true, (239103/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 43, 8, 81, 12, 98, 27], ⟨237, true, (22233/125000)⟩⟩, ⟨.polynomial 50, [11, 36], ⟨39, true, (91153/125000)⟩⟩, ⟨.polynomial 51, [12, 83], ⟨89, true, (176973/250000)⟩⟩, ⟨.polynomial 52, [16, 85], ⟨124, true, (178567/250000)⟩⟩, ⟨.polynomial 74, [7, 106, 101], ⟨24, true, (39993/125000)⟩⟩, ⟨.polynomial 53, [5, 107, 39], ⟨34, true, (482663/1000000)⟩⟩, ⟨.polynomial 1, [83, 15, 93], ⟨37, false, (365819/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, false, (365819/1000000)⟩, ⟨34, true, (482663/1000000)⟩, ⟨24, true, (39993/125000)⟩, ⟨124, true, (178567/250000)⟩, ⟨89, true, (176973/250000)⟩, ⟨39, true, (91153/125000)⟩, ⟨237, true, (22233/125000)⟩, ⟨37, true, (239103/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [84, 7, 94], ⟨79, false, (488923/1000000)⟩⟩, ⟨.polynomial 55, [48, 107, 28], ⟨49, true, (231589/500000)⟩⟩, ⟨.polynomial 56, [109, 19, 91], ⟨17, true, (147021/500000)⟩⟩, ⟨.polynomial 2, [22, 105, 99], ⟨123, true, (380751/1000000)⟩⟩, ⟨.polynomial 75, [10, 50, 98], ⟨239, true, (57509/125000)⟩⟩, ⟨.polynomial 57, [109, 108, 16], ⟨245, true, (317249/1000000)⟩⟩, ⟨.polynomial 58, [49, 108, 20], ⟨125, true, (3699/8000)⟩⟩, ⟨.polynomial 59, [109, 28, 96], ⟨127, true, (40201/125000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (40201/125000)⟩, ⟨125, true, (3699/8000)⟩, ⟨245, true, (317249/1000000)⟩, ⟨239, true, (57509/125000)⟩, ⟨123, true, (380751/1000000)⟩, ⟨17, true, (147021/500000)⟩, ⟨49, true, (231589/500000)⟩, ⟨79, false, (488923/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨127, true, (40201/125000)⟩, ⟨125, true, (3699/8000)⟩, ⟨245, true, (317249/1000000)⟩, ⟨239, true, (57509/125000)⟩, ⟨123, true, (380751/1000000)⟩, ⟨17, true, (147021/500000)⟩, ⟨49, true, (231589/500000)⟩, ⟨79, false, (488923/1000000)⟩, ⟨37, false, (365819/1000000)⟩, ⟨34, true, (482663/1000000)⟩, ⟨24, true, (39993/125000)⟩, ⟨124, true, (178567/250000)⟩, ⟨89, true, (176973/250000)⟩, ⟨39, true, (91153/125000)⟩, ⟨237, true, (22233/125000)⟩, ⟨37, true, (239103/1000000)⟩, ⟨578, true, (6573/40000)⟩, ⟨478, true, (77813/500000)⟩, ⟨27, true, (16743/125000)⟩, ⟨457, true, (131249/1000000)⟩, ⟨378, true, (97709/1000000)⟩, ⟨368, true, (111969/1000000)⟩, ⟨679, true, (15211/100000)⟩, ⟨79, true, (362207/1000000)⟩, ⟨67, true, (54021/500000)⟩, ⟨689, false, (114619/200000)⟩, ⟨467, true, (57209/500000)⟩, ⟨567, true, (151263/1000000)⟩, ⟨357, true, (72857/500000)⟩, ⟨279, false, (78967/200000)⟩, ⟨57, false, (82291/200000)⟩, ⟨68, false, (4741/12500)⟩, ⟨489, true, (39661/250000)⟩, ⟨139, true, (351493/1000000)⟩, ⟨59, true, (379301/1000000)⟩, ⟨14, true, (205853/500000)⟩, ⟨369, false, (259687/500000)⟩, ⟨367, true, (28583/250000)⟩, ⟨78, true, (3003/15625)⟩, ⟨359, true, (118417/500000)⟩, ⟨789, true, (28831/200000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 31, 32, 33, 34, 36, 38, 40, 45, 46, 47, 50, 52, 57, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 76, [28, 37, 27], ⟨356, true, (411309/1000000)⟩⟩, ⟨.polynomial 77, [38, 66, 23], ⟨369, true, (179721/500000)⟩⟩, ⟨.polynomial 61, [28, 19, 61], ⟨468, true, (90761/250000)⟩⟩, ⟨.polynomial 62, [30, 19, 62], ⟨568, true, (102147/250000)⟩⟩, ⟨.polynomial 84, [63, 26, 44], ⟨689, true, (77853/200000)⟩⟩, ⟨.polynomial 5, [87, 82, 18, 84, 56], ⟨36, true, (41741/200000)⟩⟩, ⟨.polynomial 63, [30, 18, 83, 44, 13], ⟨68, true, (192987/1000000)⟩⟩, ⟨.polynomial 64, [16, 72, 22, 76, 62], ⟨347, true, (30141/200000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (30141/200000)⟩, ⟨68, true, (192987/1000000)⟩, ⟨36, true, (41741/200000)⟩, ⟨689, true, (77853/200000)⟩, ⟨568, true, (102147/250000)⟩, ⟨468, true, (90761/250000)⟩, ⟨369, true, (179721/500000)⟩, ⟨356, true, (411309/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 8, [89, 77, 21, 78, 65], ⟨389, true, (131107/1000000)⟩⟩, ⟨.polynomial 85, [91, 74, 24, 48, 64], ⟨357, true, (14593/100000)⟩⟩, ⟨.polynomial 65, [14, 80, 86, 81, 59], ⟨138, true, (137359/1000000)⟩⟩, ⟨.polynomial 12, [22, 78, 84, 82, 58], ⟨146, true, (93579/500000)⟩⟩, ⟨.polynomial 13, [13, 79, 85, 80, 59], ⟨156, true, (39211/250000)⟩⟩, ⟨.polynomial 86, [92, 8, 90, 9, 44], ⟨569, true, (97817/500000)⟩⟩, ⟨.polynomial 16, [19, 79, 37, 80, 22], ⟨179, true, (83417/500000)⟩⟩, ⟨.polynomial 79, [53, 80, 38, 35, 23], ⟨789, true, (36401/250000)⟩⟩]
def state51 : List Endpoint := [⟨789, true, (36401/250000)⟩, ⟨179, true, (83417/500000)⟩, ⟨569, true, (97817/500000)⟩, ⟨156, true, (39211/250000)⟩, ⟨146, true, (93579/500000)⟩, ⟨138, true, (137359/1000000)⟩, ⟨357, true, (14593/100000)⟩, ⟨389, true, (131107/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [29, 78, 50, 85, 69], ⟨359, true, (238681/1000000)⟩⟩, ⟨.polynomial 80, [23, 15, 94, 86, 72], ⟨469, true, (24013/100000)⟩⟩, ⟨.polynomial 19, [52, 50, 30, 80, 71], ⟨589, true, (155917/1000000)⟩⟩, ⟨.polynomial 22, [21, 97, 83, 103, 30, 98, 63], ⟨46, true, (131629/1000000)⟩⟩, ⟨.polynomial 92, [83, 43, 1, 100, 82, 58, 50], ⟨489, true, (3211/20000)⟩⟩, ⟨.polynomial 67, [4, 39, 55, 35, 34, 95, 77], ⟨279, true, (153/800)⟩⟩, ⟨.polynomial 68, [84, 40, 56, 97, 28, 96, 51], ⟨45, true, (57497/250000)⟩⟩, ⟨.polynomial 25, [58, 88, 28, 92, 103, 56, 78], ⟨147, true, (51137/250000)⟩⟩]
def state52 : List Endpoint := [⟨147, true, (51137/250000)⟩, ⟨45, true, (57497/250000)⟩, ⟨279, true, (153/800)⟩, ⟨489, true, (3211/20000)⟩, ⟨46, true, (131629/1000000)⟩, ⟨589, true, (155917/1000000)⟩, ⟨469, true, (24013/100000)⟩, ⟨359, true, (238681/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 26, [48, 15, 83, 37, 17, 89, 60], ⟨78, true, (96203/500000)⟩⟩, ⟨.polynomial 87, [8, 105, 59, 17, 38, 44, 81], ⟨479, true, (20019/100000)⟩⟩, ⟨.polynomial 82, [111, 12, 29, 105, 109, 25, 81], ⟨256, true, (53511/250000)⟩⟩, ⟨.polynomial 30, [108, 49, 18, 51, 40, 86, 77], ⟨367, true, (917/8000)⟩⟩, ⟨.polynomial 88, [2, 49, 93, 25, 97, 87, 53], ⟨347, true, (151537/1000000)⟩⟩, ⟨.polynomial 89, [114, 13, 32, 4, 112, 49, 84], ⟨278, true, (157513/1000000)⟩⟩, ⟨.polynomial 34, [24, 85, 107], ⟨369, false, (519321/1000000)⟩⟩, ⟨.polynomial 35, [11, 109, 19], ⟨14, true, (411787/1000000)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (411787/1000000)⟩, ⟨369, false, (519321/1000000)⟩, ⟨278, true, (157513/1000000)⟩, ⟨347, true, (151537/1000000)⟩, ⟨367, true, (917/8000)⟩, ⟨256, true, (53511/250000)⟩, ⟨479, true, (20019/100000)⟩, ⟨78, true, (96203/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨14, true, (411787/1000000)⟩, ⟨369, false, (519321/1000000)⟩, ⟨278, true, (157513/1000000)⟩, ⟨347, true, (151537/1000000)⟩, ⟨367, true, (917/8000)⟩, ⟨256, true, (53511/250000)⟩, ⟨479, true, (20019/100000)⟩, ⟨78, true, (96203/500000)⟩, ⟨147, true, (51137/250000)⟩, ⟨45, true, (57497/250000)⟩, ⟨279, true, (153/800)⟩, ⟨489, true, (3211/20000)⟩, ⟨46, true, (131629/1000000)⟩, ⟨589, true, (155917/1000000)⟩, ⟨469, true, (24013/100000)⟩, ⟨359, true, (238681/1000000)⟩, ⟨789, true, (36401/250000)⟩, ⟨179, true, (83417/500000)⟩, ⟨569, true, (97817/500000)⟩, ⟨156, true, (39211/250000)⟩, ⟨146, true, (93579/500000)⟩, ⟨138, true, (137359/1000000)⟩, ⟨357, true, (14593/100000)⟩, ⟨36, true, (41741/200000)⟩, ⟨568, true, (102147/250000)⟩, ⟨468, true, (90761/250000)⟩, ⟨127, true, (40201/125000)⟩, ⟨245, true, (317249/1000000)⟩, ⟨79, false, (488923/1000000)⟩, ⟨24, true, (39993/125000)⟩, ⟨124, true, (178567/250000)⟩, ⟨39, true, (91153/125000)⟩, ⟨237, true, (22233/125000)⟩, ⟨37, true, (239103/1000000)⟩, ⟨478, true, (77813/500000)⟩, ⟨27, true, (16743/125000)⟩, ⟨457, true, (131249/1000000)⟩, ⟨679, true, (15211/100000)⟩, ⟨79, true, (362207/1000000)⟩, ⟨67, true, (54021/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 29, 32, 34, 39, 42, 43, 45, 46, 47, 49, 50, 51, 54, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [12, 76, 14], ⟨49, true, (464759/1000000)⟩⟩, ⟨.polynomial 37, [79, 77, 19], ⟨59, true, (190817/500000)⟩⟩, ⟨.polynomial 72, [9, 40, 51], ⟨789, false, (315327/1000000)⟩⟩, ⟨.polynomial 90, [35, 76, 25], ⟨235, true, (208397/500000)⟩⟩, ⟨.polynomial 73, [36, 14, 68], ⟨239, true, (231057/500000)⟩⟩, ⟨.polynomial 42, [10, 77, 24], ⟨125, true, (28993/62500)⟩⟩, ⟨.polynomial 44, [71, 70, 23], ⟨139, true, (176417/500000)⟩⟩, ⟨.polynomial 45, [11, 71, 44], ⟨369, true, (71947/200000)⟩⟩]
def state54 : List Endpoint := [⟨369, true, (71947/200000)⟩, ⟨139, true, (176417/500000)⟩, ⟨125, true, (28993/62500)⟩, ⟨239, true, (231057/500000)⟩, ⟨235, true, (208397/500000)⟩, ⟨789, false, (315327/1000000)⟩, ⟨59, true, (190817/500000)⟩, ⟨49, true, (464759/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [65, 79, 84, 91, 17, 35, 69], ⟨456, true, (166763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [63, 1, 85, 32, 89, 58], ⟨68, false, (377027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [64, 2, 86, 33, 9, 78], ⟨469, true, (60247/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [65, 75, 49, 44, 66, 9], ⟨57, false, (102409/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [66, 76, 50, 45, 94, 57], ⟨279, false, (197093/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [67, 77, 51, 46, 94, 28], ⟨357, true, (146467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [67, 48, 21, 93, 92, 5, 38], ⟨567, true, (151757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [66, 34, 92, 93, 44, 42, 45], ⟨246, true, (2999/8000)⟩⟩]
def state55 : List Endpoint := [⟨246, true, (2999/8000)⟩, ⟨567, true, (151757/1000000)⟩, ⟨357, true, (146467/1000000)⟩, ⟨279, false, (197093/500000)⟩, ⟨57, false, (102409/250000)⟩, ⟨469, true, (60247/250000)⟩, ⟨68, false, (377027/1000000)⟩, ⟨456, true, (166763/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [67, 35, 93, 94, 51, 89, 42], ⟨267, true, (27143/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [67, 35, 93, 95, 101, 13, 12], ⟨236, true, (97831/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [68, 36, 94, 96, 97, 54, 24], ⟨467, true, (28637/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [47, 56, 95, 58, 68, 16], ⟨689, false, (286103/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [67, 6, 93, 52, 103, 43, 98], ⟨67, true, (108049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [68, 7, 94, 53, 103, 52, 19], ⟨79, true, (363091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [69, 8, 95, 54, 93, 14, 40], ⟨679, true, (19153/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [69, 89, 95, 5, 17, 90], ⟨156, true, (15707/100000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (15707/100000)⟩, ⟨679, true, (19153/125000)⟩, ⟨79, true, (363091/1000000)⟩, ⟨67, true, (108049/1000000)⟩, ⟨689, false, (286103/500000)⟩, ⟨467, true, (28637/250000)⟩, ⟨236, true, (97831/500000)⟩, ⟨267, true, (27143/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 44, 96, 8, 99, 93, 45], ⟨368, true, (112089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 33, 51, 99, 100, 94, 46], ⟨378, true, (19547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 42, 36, 28, 53, 88, 87], ⟨457, true, (32927/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [28, 4, 91, 31, 111, 110, 109], ⟨27, true, (67027/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [29, 5, 92, 32, 97, 53, 39], ⟨478, true, (156269/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [30, 6, 93, 33, 69, 53, 42], ⟨578, true, (165207/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 46, 7, 88, 53, 110, 61], ⟨37, true, (119799/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 47, 8, 89, 13, 106, 26], ⟨237, true, (35823/200000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (35823/200000)⟩, ⟨37, true, (119799/500000)⟩, ⟨578, true, (165207/1000000)⟩, ⟨478, true, (156269/1000000)⟩, ⟨27, true, (67027/500000)⟩, ⟨457, true, (32927/250000)⟩, ⟨378, true, (19547/200000)⟩, ⟨368, true, (112089/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨237, true, (35823/200000)⟩, ⟨37, true, (119799/500000)⟩, ⟨578, true, (165207/1000000)⟩, ⟨478, true, (156269/1000000)⟩, ⟨27, true, (67027/500000)⟩, ⟨457, true, (32927/250000)⟩, ⟨378, true, (19547/200000)⟩, ⟨368, true, (112089/1000000)⟩, ⟨156, true, (15707/100000)⟩, ⟨679, true, (19153/125000)⟩, ⟨79, true, (363091/1000000)⟩, ⟨67, true, (108049/1000000)⟩, ⟨689, false, (286103/500000)⟩, ⟨467, true, (28637/250000)⟩, ⟨236, true, (97831/500000)⟩, ⟨267, true, (27143/200000)⟩, ⟨567, true, (151757/1000000)⟩, ⟨279, false, (197093/500000)⟩, ⟨57, false, (102409/250000)⟩, ⟨469, true, (60247/250000)⟩, ⟨68, false, (377027/1000000)⟩, ⟨139, true, (176417/500000)⟩, ⟨59, true, (190817/500000)⟩, ⟨14, true, (411787/1000000)⟩, ⟨369, false, (519321/1000000)⟩, ⟨347, true, (151537/1000000)⟩, ⟨367, true, (917/8000)⟩, ⟨256, true, (53511/250000)⟩, ⟨78, true, (96203/500000)⟩, ⟨279, true, (153/800)⟩, ⟨489, true, (3211/20000)⟩, ⟨46, true, (131629/1000000)⟩, ⟨359, true, (238681/1000000)⟩, ⟨789, true, (36401/250000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨123, false, (155712079439/250000000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (73507539103/125000000000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 25, 30, 32, 33, 35, 36, 37, 39, 42, 43, 44, 47, 48, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 50, [11, 26], ⟨39, true, (182381/250000)⟩⟩, ⟨.polynomial 51, [12, 53], ⟨89, true, (707899/1000000)⟩⟩, ⟨.polynomial 52, [15, 55], ⟨124, true, (357199/500000)⟩⟩, ⟨.polynomial 74, [7, 76, 71], ⟨24, true, (160027/500000)⟩⟩, ⟨.polynomial 1, [52, 14, 62], ⟨37, false, (72987/200000)⟩⟩, ⟨.polynomial 1, [53, 6, 63], ⟨79, false, (122107/250000)⟩⟩, ⟨.polynomial 55, [37, 76, 25], ⟨49, true, (465617/1000000)⟩⟩, ⟨.polynomial 56, [78, 18, 60], ⟨17, true, (294049/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (294049/1000000)⟩, ⟨49, true, (465617/1000000)⟩, ⟨79, false, (122107/250000)⟩, ⟨37, false, (72987/200000)⟩, ⟨24, true, (160027/500000)⟩, ⟨124, true, (357199/500000)⟩, ⟨89, true, (707899/1000000)⟩, ⟨39, true, (182381/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 2, [22, 74, 68], ⟨123, true, (190831/500000)⟩⟩, ⟨.polynomial 75, [9, 38, 67], ⟨239, true, (92673/200000)⟩⟩, ⟨.polynomial 57, [78, 77, 15], ⟨245, true, (79427/250000)⟩⟩, ⟨.polynomial 58, [38, 77, 19], ⟨125, true, (232057/500000)⟩⟩, ⟨.polynomial 59, [78, 27, 65], ⟨127, true, (64343/200000)⟩⟩, ⟨.polynomial 77, [39, 71, 22], ⟨369, true, (360849/1000000)⟩⟩, ⟨.polynomial 61, [27, 17, 66], ⟨468, true, (363817/1000000)⟩⟩, ⟨.polynomial 62, [31, 17, 67], ⟨568, true, (102491/250000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (102491/250000)⟩, ⟨468, true, (363817/1000000)⟩, ⟨369, true, (360849/1000000)⟩, ⟨127, true, (64343/200000)⟩, ⟨125, true, (232057/500000)⟩, ⟨245, true, (79427/250000)⟩, ⟨239, true, (92673/200000)⟩, ⟨123, true, (190831/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 84, [68, 25, 49], ⟨689, true, (97957/250000)⟩⟩, ⟨.polynomial 5, [92, 87, 16, 89, 61], ⟨36, true, (167/800)⟩⟩, ⟨.polynomial 63, [29, 16, 88, 46, 12], ⟨68, true, (38647/200000)⟩⟩, ⟨.polynomial 8, [93, 81, 18, 82, 69], ⟨389, true, (65571/500000)⟩⟩, ⟨.polynomial 85, [95, 78, 21, 52, 68], ⟨357, true, (146611/1000000)⟩⟩, ⟨.polynomial 65, [12, 84, 90, 85, 63], ⟨138, true, (27499/200000)⟩⟩, ⟨.polynomial 12, [19, 82, 88, 86, 62], ⟨146, true, (187177/1000000)⟩⟩, ⟨.polynomial 13, [11, 83, 89, 84, 63], ⟨156, true, (9819/62500)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (9819/62500)⟩, ⟨146, true, (187177/1000000)⟩, ⟨138, true, (27499/200000)⟩, ⟨357, true, (146611/1000000)⟩, ⟨389, true, (65571/500000)⟩, ⟨68, true, (38647/200000)⟩, ⟨36, true, (167/800)⟩, ⟨689, true, (97957/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 86, [96, 7, 94, 8, 44], ⟨569, true, (7911/40000)⟩⟩, ⟨.polynomial 16, [17, 83, 35, 84, 20], ⟨179, true, (33493/200000)⟩⟩, ⟨.polynomial 79, [54, 84, 36, 32, 21], ⟨789, true, (146273/1000000)⟩⟩, ⟨.polynomial 18, [26, 82, 49, 89, 73], ⟨359, true, (239667/1000000)⟩⟩, ⟨.polynomial 80, [21, 14, 98, 90, 76], ⟨469, true, (48399/200000)⟩⟩, ⟨.polynomial 19, [51, 59, 27, 84, 75], ⟨589, true, (39319/250000)⟩⟩, ⟨.polynomial 22, [19, 101, 87, 107, 27, 102, 67], ⟨46, true, (26339/200000)⟩⟩, ⟨.polynomial 92, [87, 41, 1, 104, 86, 59, 49], ⟨489, true, (161821/1000000)⟩⟩]
def state61 : List Endpoint := [⟨489, true, (161821/1000000)⟩, ⟨46, true, (26339/200000)⟩, ⟨589, true, (39319/250000)⟩, ⟨469, true, (48399/200000)⟩, ⟨359, true, (239667/1000000)⟩, ⟨789, true, (146273/1000000)⟩, ⟨179, true, (33493/200000)⟩, ⟨569, true, (7911/40000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [4, 36, 54, 32, 31, 99, 81], ⟨279, true, (192483/1000000)⟩⟩, ⟨.polynomial 68, [88, 37, 55, 101, 26, 100, 50], ⟨45, true, (115759/500000)⟩⟩, ⟨.polynomial 25, [57, 92, 26, 96, 107, 55, 82], ⟨147, true, (25589/125000)⟩⟩, ⟨.polynomial 26, [46, 15, 87, 34, 16, 93, 59], ⟨78, true, (48133/250000)⟩⟩, ⟨.polynomial 87, [8, 109, 58, 61, 35, 41, 85], ⟨479, true, (12593/62500)⟩⟩, ⟨.polynomial 30, [111, 46, 17, 48, 36, 89, 80], ⟨367, true, (114811/1000000)⟩⟩, ⟨.polynomial 88, [1, 45, 96, 23, 100, 90, 50], ⟨347, true, (76097/500000)⟩⟩, ⟨.polynomial 89, [117, 12, 29, 3, 115, 45, 87], ⟨278, true, (3961/25000)⟩⟩]
def state62 : List Endpoint := [⟨278, true, (3961/25000)⟩, ⟨347, true, (76097/500000)⟩, ⟨367, true, (114811/1000000)⟩, ⟨479, true, (12593/62500)⟩, ⟨78, true, (48133/250000)⟩, ⟨147, true, (25589/125000)⟩, ⟨45, true, (115759/500000)⟩, ⟨279, true, (192483/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨278, true, (3961/25000)⟩, ⟨347, true, (76097/500000)⟩, ⟨367, true, (114811/1000000)⟩, ⟨479, true, (12593/62500)⟩, ⟨78, true, (48133/250000)⟩, ⟨147, true, (25589/125000)⟩, ⟨45, true, (115759/500000)⟩, ⟨279, true, (192483/1000000)⟩, ⟨489, true, (161821/1000000)⟩, ⟨46, true, (26339/200000)⟩, ⟨589, true, (39319/250000)⟩, ⟨469, true, (48399/200000)⟩, ⟨789, true, (146273/1000000)⟩, ⟨179, true, (33493/200000)⟩, ⟨569, true, (7911/40000)⟩, ⟨156, true, (9819/62500)⟩, ⟨146, true, (187177/1000000)⟩, ⟨138, true, (27499/200000)⟩, ⟨357, true, (146611/1000000)⟩, ⟨36, true, (167/800)⟩, ⟨568, true, (102491/250000)⟩, ⟨468, true, (363817/1000000)⟩, ⟨127, true, (64343/200000)⟩, ⟨245, true, (79427/250000)⟩, ⟨79, false, (122107/250000)⟩, ⟨24, true, (160027/500000)⟩, ⟨124, true, (357199/500000)⟩, ⟨39, true, (182381/250000)⟩, ⟨237, true, (35823/200000)⟩, ⟨37, true, (119799/500000)⟩, ⟨478, true, (156269/1000000)⟩, ⟨27, true, (67027/500000)⟩, ⟨457, true, (32927/250000)⟩, ⟨679, true, (19153/125000)⟩, ⟨79, true, (363091/1000000)⟩, ⟨67, true, (108049/1000000)⟩, ⟨59, true, (190817/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨15, false, (81007384227/125000000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 27, 29, 34, 36, 37, 39, 40, 41, 43, 44, 45, 49, 50, 51, 62, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 93, [76, 50, 36], ⟨359, true, (60003/250000)⟩⟩, ⟨.polynomial 34, [20, 51, 72], ⟨369, false, (129819/250000)⟩⟩, ⟨.polynomial 35, [11, 74, 18], ⟨14, true, (12871/31250)⟩⟩, ⟨.polynomial 71, [12, 74, 14], ⟨49, true, (46669/100000)⟩⟩, ⟨.polynomial 37, [77, 75, 18], ⟨59, true, (15351/40000)⟩⟩, ⟨.polynomial 72, [9, 39, 50], ⟨789, false, (314317/1000000)⟩⟩, ⟨.polynomial 90, [34, 74, 24], ⟨235, true, (209363/500000)⟩⟩, ⟨.polynomial 73, [35, 14, 67], ⟨239, true, (232299/500000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (232299/500000)⟩, ⟨235, true, (209363/500000)⟩, ⟨789, false, (314317/1000000)⟩, ⟨59, true, (15351/40000)⟩, ⟨49, true, (46669/100000)⟩, ⟨14, true, (12871/31250)⟩, ⟨369, false, (129819/250000)⟩, ⟨359, true, (60003/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [69, 68, 21], ⟨139, true, (70693/200000)⟩⟩, ⟨.polynomial 45, [11, 69, 42], ⟨369, true, (72207/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [63, 76, 81, 88, 16, 33, 67], ⟨456, true, (16717/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [61, 1, 82, 30, 86, 56], ⟨68, false, (375649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [62, 2, 83, 31, 8, 75], ⟨469, true, (242573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [63, 73, 47, 42, 64, 8], ⟨57, false, (204127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [64, 74, 48, 43, 91, 56], ⟨279, false, (78751/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [65, 75, 49, 44, 91, 14], ⟨357, true, (147/1000)⟩⟩]
def state64 : List Endpoint := [⟨357, true, (147/1000)⟩, ⟨279, false, (78751/200000)⟩, ⟨57, false, (204127/500000)⟩, ⟨469, true, (242573/1000000)⟩, ⟨68, false, (375649/1000000)⟩, ⟨456, true, (16717/100000)⟩, ⟨369, true, (72207/200000)⟩, ⟨139, true, (70693/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [65, 46, 20, 90, 89, 5, 36], ⟨567, true, (9503/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [64, 32, 89, 90, 42, 40, 43], ⟨246, true, (375203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 33, 90, 91, 49, 86, 40], ⟨267, true, (67887/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [65, 33, 90, 92, 98, 12, 11], ⟨236, true, (196317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [66, 34, 91, 93, 94, 52, 23], ⟨467, true, (14351/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [45, 54, 92, 56, 66, 15], ⟨689, false, (5717/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [65, 6, 90, 50, 100, 41, 95], ⟨67, true, (21611/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [66, 7, 91, 51, 100, 50, 18], ⟨79, true, (181923/500000)⟩⟩]
def state65 : List Endpoint := [⟨79, true, (181923/500000)⟩, ⟨67, true, (21611/200000)⟩, ⟨689, false, (5717/10000)⟩, ⟨467, true, (14351/125000)⟩, ⟨236, true, (196317/1000000)⟩, ⟨267, true, (67887/500000)⟩, ⟨246, true, (375203/1000000)⟩, ⟨567, true, (9503/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [67, 8, 92, 52, 90, 14, 38], ⟨679, true, (154109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 41, 92, 7, 95, 89, 42], ⟨368, true, (28041/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 31, 48, 95, 96, 90, 43], ⟨378, true, (391/4000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [66, 39, 34, 27, 50, 85, 84], ⟨457, true, (26393/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [26, 3, 88, 30, 107, 106, 105], ⟨27, true, (33531/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [27, 4, 89, 31, 93, 50, 37], ⟨478, true, (78359/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 5, 90, 32, 67, 50, 40], ⟨578, true, (165781/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 43, 6, 85, 50, 106, 58], ⟨37, true, (1919/8000)⟩⟩]
def state66 : List Endpoint := [⟨37, true, (1919/8000)⟩, ⟨578, true, (165781/1000000)⟩, ⟨478, true, (78359/500000)⟩, ⟨27, true, (33531/250000)⟩, ⟨457, true, (26393/200000)⟩, ⟨378, true, (391/4000)⟩, ⟨368, true, (28041/250000)⟩, ⟨679, true, (154109/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨37, true, (1919/8000)⟩, ⟨578, true, (165781/1000000)⟩, ⟨478, true, (78359/500000)⟩, ⟨27, true, (33531/250000)⟩, ⟨457, true, (26393/200000)⟩, ⟨378, true, (391/4000)⟩, ⟨368, true, (28041/250000)⟩, ⟨679, true, (154109/1000000)⟩, ⟨79, true, (181923/500000)⟩, ⟨67, true, (21611/200000)⟩, ⟨689, false, (5717/10000)⟩, ⟨467, true, (14351/125000)⟩, ⟨236, true, (196317/1000000)⟩, ⟨267, true, (67887/500000)⟩, ⟨567, true, (9503/62500)⟩, ⟨279, false, (78751/200000)⟩, ⟨57, false, (204127/500000)⟩, ⟨469, true, (242573/1000000)⟩, ⟨68, false, (375649/1000000)⟩, ⟨139, true, (70693/200000)⟩, ⟨239, true, (232299/500000)⟩, ⟨59, true, (15351/40000)⟩, ⟨14, true, (12871/31250)⟩, ⟨369, false, (129819/250000)⟩, ⟨359, true, (60003/250000)⟩, ⟨347, true, (76097/500000)⟩, ⟨367, true, (114811/1000000)⟩, ⟨78, true, (48133/250000)⟩, ⟨279, true, (192483/1000000)⟩, ⟨489, true, (161821/1000000)⟩, ⟨46, true, (26339/200000)⟩, ⟨789, true, (146273/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨125, false, (204966021317/250000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨234, false, (155712079439/250000000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32223/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (134796518467/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 24, 27, 29, 30, 31, 33, 34, 36, 39, 40, 41, 44, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 31, 7, 48, 12, 63, 20], ⟨237, true, (179883/1000000)⟩⟩, ⟨.polynomial 50, [10, 27], ⟨39, true, (182429/250000)⟩⟩, ⟨.polynomial 51, [11, 50], ⟨89, true, (141581/200000)⟩⟩, ⟨.polynomial 52, [14, 52], ⟨124, true, (357329/500000)⟩⟩, ⟨.polynomial 1, [48, 12, 58], ⟨37, false, (18209/50000)⟩⟩, ⟨.polynomial 1, [49, 5, 59], ⟨79, false, (488151/1000000)⟩⟩, ⟨.polynomial 55, [36, 70, 23], ⟨49, true, (116817/250000)⟩⟩, ⟨.polynomial 56, [72, 16, 56], ⟨17, true, (58811/200000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (58811/200000)⟩, ⟨49, true, (116817/250000)⟩, ⟨79, false, (488151/1000000)⟩, ⟨37, false, (18209/50000)⟩, ⟨124, true, (357329/500000)⟩, ⟨89, true, (141581/200000)⟩, ⟨39, true, (182429/250000)⟩, ⟨237, true, (179883/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 2, [20, 68, 63], ⟨123, true, (382317/1000000)⟩⟩, ⟨.polynomial 75, [8, 37, 63], ⟨239, true, (232683/500000)⟩⟩, ⟨.polynomial 57, [72, 71, 14], ⟨245, true, (63593/200000)⟩⟩, ⟨.polynomial 59, [71, 24, 60], ⟨127, true, (160887/500000)⟩⟩, ⟨.polynomial 77, [38, 66, 19], ⟨369, true, (1131/3125)⟩⟩, ⟨.polynomial 61, [24, 15, 61], ⟨468, true, (182263/500000)⟩⟩, ⟨.polynomial 62, [28, 15, 62], ⟨568, true, (410829/1000000)⟩⟩, ⟨.polynomial 84, [63, 22, 46], ⟨689, true, (196691/500000)⟩⟩]
def state68 : List Endpoint := [⟨689, true, (196691/500000)⟩, ⟨568, true, (410829/1000000)⟩, ⟨468, true, (182263/500000)⟩, ⟨369, true, (1131/3125)⟩, ⟨127, true, (160887/500000)⟩, ⟨245, true, (63593/200000)⟩, ⟨239, true, (232683/500000)⟩, ⟨123, true, (382317/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 5, [85, 80, 14, 82, 57], ⟨36, true, (104389/500000)⟩⟩, ⟨.polynomial 63, [26, 14, 81, 44, 11], ⟨68, true, (96689/500000)⟩⟩, ⟨.polynomial 8, [86, 74, 16, 75, 64], ⟨389, true, (32791/250000)⟩⟩, ⟨.polynomial 85, [88, 73, 19, 43, 63], ⟨357, true, (147081/1000000)⟩⟩, ⟨.polynomial 65, [11, 77, 83, 78, 59], ⟨138, true, (137593/1000000)⟩⟩, ⟨.polynomial 86, [87, 5, 85, 6, 39], ⟨569, true, (199099/1000000)⟩⟩, ⟨.polynomial 79, [49, 76, 30, 27, 17], ⟨789, true, (73413/500000)⟩⟩, ⟨.polynomial 18, [21, 74, 44, 79, 65], ⟨359, true, (240563/1000000)⟩⟩]
def state69 : List Endpoint := [⟨359, true, (240563/1000000)⟩, ⟨789, true, (73413/500000)⟩, ⟨569, true, (199099/1000000)⟩, ⟨138, true, (137593/1000000)⟩, ⟨357, true, (147081/1000000)⟩, ⟨389, true, (32791/250000)⟩, ⟨68, true, (96689/500000)⟩, ⟨36, true, (104389/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 80, [17, 11, 88, 80, 68], ⟨469, true, (24333/100000)⟩⟩, ⟨.polynomial 19, [46, 54, 22, 76, 67], ⟨589, true, (79153/500000)⟩⟩, ⟨.polynomial 22, [15, 91, 79, 97, 22, 92, 61], ⟨46, true, (65877/500000)⟩⟩, ⟨.polynomial 92, [79, 35, 1, 94, 78, 54, 43], ⟨489, true, (40701/250000)⟩⟩, ⟨.polynomial 67, [4, 31, 49, 27, 26, 89, 73], ⟨279, true, (48359/250000)⟩⟩, ⟨.polynomial 68, [80, 32, 50, 91, 22, 90, 44], ⟨45, true, (58171/250000)⟩⟩, ⟨.polynomial 25, [52, 84, 22, 86, 97, 49, 74], ⟨147, true, (40959/200000)⟩⟩, ⟨.polynomial 26, [40, 12, 79, 29, 13, 85, 54], ⟨78, true, (38523/200000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (38523/200000)⟩, ⟨147, true, (40959/200000)⟩, ⟨45, true, (58171/250000)⟩, ⟨279, true, (48359/250000)⟩, ⟨489, true, (40701/250000)⟩, ⟨46, true, (65877/500000)⟩, ⟨589, true, (79153/500000)⟩, ⟨469, true, (24333/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨78, true, (38523/200000)⟩, ⟨147, true, (40959/200000)⟩, ⟨45, true, (58171/250000)⟩, ⟨279, true, (48359/250000)⟩, ⟨489, true, (40701/250000)⟩, ⟨46, true, (65877/500000)⟩, ⟨589, true, (79153/500000)⟩, ⟨469, true, (24333/100000)⟩, ⟨359, true, (240563/1000000)⟩, ⟨789, true, (73413/500000)⟩, ⟨569, true, (199099/1000000)⟩, ⟨138, true, (137593/1000000)⟩, ⟨357, true, (147081/1000000)⟩, ⟨389, true, (32791/250000)⟩, ⟨36, true, (104389/500000)⟩, ⟨568, true, (410829/1000000)⟩, ⟨468, true, (182263/500000)⟩, ⟨127, true, (160887/500000)⟩, ⟨245, true, (63593/200000)⟩, ⟨239, true, (232683/500000)⟩, ⟨79, false, (488151/1000000)⟩, ⟨39, true, (182429/250000)⟩, ⟨237, true, (179883/1000000)⟩, ⟨37, true, (1919/8000)⟩, ⟨478, true, (78359/500000)⟩, ⟨457, true, (26393/200000)⟩, ⟨378, true, (391/4000)⟩, ⟨368, true, (28041/250000)⟩, ⟨679, true, (154109/1000000)⟩, ⟨79, true, (181923/500000)⟩, ⟨67, true, (21611/200000)⟩, ⟨689, false, (5717/10000)⟩, ⟨59, true, (15351/40000)⟩, ⟨347, true, (76097/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨289, false, (4217624801/5000000000)⟩, ⟨124, false, (217777/250000)⟩, ⟨239, false, (715007/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 26, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 53, 57, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 87, [8, 65, 32, 33, 21, 25, 45], ⟨479, true, (101243/500000)⟩⟩, ⟨.polynomial 30, [67, 29, 14, 31, 22, 49, 41], ⟨367, true, (57477/500000)⟩⟩, ⟨.polynomial 88, [1, 29, 55, 18, 57, 50, 33], ⟨347, true, (152667/1000000)⟩⟩, ⟨.polynomial 89, [73, 12, 22, 3, 71, 29, 47], ⟨278, true, (9939/62500)⟩⟩, ⟨.polynomial 93, [71, 48, 36], ⟨359, true, (242153/1000000)⟩⟩, ⟨.polynomial 34, [19, 49, 67], ⟨369, false, (32453/62500)⟩⟩, ⟨.polynomial 71, [11, 68, 13], ⟨49, true, (117021/250000)⟩⟩, ⟨.polynomial 37, [71, 69, 17], ⟨59, true, (385099/1000000)⟩⟩]
def state71 : List Endpoint := [⟨59, true, (385099/1000000)⟩, ⟨49, true, (117021/250000)⟩, ⟨369, false, (32453/62500)⟩, ⟨359, true, (242153/1000000)⟩, ⟨278, true, (9939/62500)⟩, ⟨347, true, (152667/1000000)⟩, ⟨367, true, (57477/500000)⟩, ⟨479, true, (101243/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [8, 37, 48], ⟨789, false, (313479/1000000)⟩⟩, ⟨.polynomial 90, [31, 68, 21], ⟨235, true, (104991/250000)⟩⟩, ⟨.polynomial 73, [32, 13, 63], ⟨239, true, (466319/1000000)⟩⟩, ⟨.polynomial 45, [9, 64, 39], ⟨369, true, (362063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [59, 69, 74, 81, 14, 30, 63], ⟨456, true, (8373/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [57, 1, 75, 27, 79, 53], ⟨68, false, (2341/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [58, 2, 76, 28, 7, 69], ⟨469, true, (60943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [59, 68, 44, 38, 60, 7], ⟨57, false, (407443/1000000)⟩⟩]
def state72 : List Endpoint := [⟨57, false, (407443/1000000)⟩, ⟨469, true, (60943/250000)⟩, ⟨68, false, (2341/6250)⟩, ⟨456, true, (8373/50000)⟩, ⟨369, true, (362063/1000000)⟩, ⟨239, true, (466319/1000000)⟩, ⟨235, true, (104991/250000)⟩, ⟨789, false, (313479/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [60, 69, 45, 39, 84, 54], ⟨279, false, (393513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [61, 70, 46, 40, 84, 12], ⟨357, true, (73853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [61, 42, 18, 83, 82, 5, 33], ⟨567, true, (1903/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 29, 81, 83, 89, 9, 8], ⟨236, true, (39351/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [61, 30, 82, 84, 85, 45, 19], ⟨467, true, (57497/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [41, 49, 83, 51, 61, 12], ⟨689, false, (3571/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [61, 4, 81, 44, 91, 36, 86], ⟨67, true, (108059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [62, 5, 82, 45, 91, 44, 15], ⟨79, true, (91079/250000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (91079/250000)⟩, ⟨67, true, (108059/1000000)⟩, ⟨689, false, (3571/6250)⟩, ⟨467, true, (57497/500000)⟩, ⟨236, true, (39351/200000)⟩, ⟨567, true, (1903/12500)⟩, ⟨357, true, (73853/500000)⟩, ⟨279, false, (393513/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [63, 6, 83, 46, 81, 12, 34], ⟨679, true, (154689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 26, 42, 85, 86, 81, 36], ⟨378, true, (611/6250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 35, 29, 22, 44, 78, 77], ⟨457, true, (132157/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [21, 2, 80, 25, 97, 96, 95], ⟨27, true, (134177/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [22, 3, 81, 26, 84, 44, 32], ⟨478, true, (31417/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [23, 4, 82, 27, 63, 44, 35], ⟨578, true, (33237/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 39, 5, 78, 44, 96, 51], ⟨37, true, (60019/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 40, 6, 79, 11, 92, 20], ⟨237, true, (180427/1000000)⟩⟩]
def state74 : List Endpoint := [⟨237, true, (180427/1000000)⟩, ⟨37, true, (60019/250000)⟩, ⟨578, true, (33237/200000)⟩, ⟨478, true, (31417/200000)⟩, ⟨27, true, (134177/1000000)⟩, ⟨457, true, (132157/1000000)⟩, ⟨378, true, (611/6250)⟩, ⟨679, true, (154689/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨237, true, (180427/1000000)⟩, ⟨37, true, (60019/250000)⟩, ⟨578, true, (33237/200000)⟩, ⟨478, true, (31417/200000)⟩, ⟨27, true, (134177/1000000)⟩, ⟨457, true, (132157/1000000)⟩, ⟨378, true, (611/6250)⟩, ⟨679, true, (154689/1000000)⟩, ⟨79, true, (91079/250000)⟩, ⟨67, true, (108059/1000000)⟩, ⟨467, true, (57497/500000)⟩, ⟨567, true, (1903/12500)⟩, ⟨279, false, (393513/1000000)⟩, ⟨57, false, (407443/1000000)⟩, ⟨469, true, (60943/250000)⟩, ⟨68, false, (2341/6250)⟩, ⟨59, true, (385099/1000000)⟩, ⟨369, false, (32453/62500)⟩, ⟨359, true, (242153/1000000)⟩, ⟨347, true, (152667/1000000)⟩, ⟨367, true, (57477/500000)⟩, ⟨78, true, (38523/200000)⟩, ⟨489, true, (40701/250000)⟩, ⟨46, true, (65877/500000)⟩, ⟨789, true, (73413/500000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨49, false, (161633512743/200000000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨29, false, (455440247941/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 24, 26, 27, 29, 30, 32, 36, 37, 41, 66, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 50, [9, 20], ⟨39, true, (729863/1000000)⟩⟩, ⟨.polynomial 51, [10, 37], ⟨89, true, (707909/1000000)⟩⟩, ⟨.polynomial 1, [34, 10, 43], ⟨37, false, (36371/100000)⟩⟩, ⟨.polynomial 1, [35, 4, 44], ⟨79, false, (9759/20000)⟩⟩, ⟨.polynomial 55, [27, 54, 18], ⟨49, true, (234263/500000)⟩⟩, ⟨.polynomial 57, [53, 52, 10], ⟨245, true, (318157/1000000)⟩⟩, ⟨.polynomial 61, [16, 9, 42], ⟨468, true, (365079/1000000)⟩⟩, ⟨.polynomial 62, [18, 9, 43], ⟨568, true, (16457/40000)⟩⟩]
def state75 : List Endpoint := [⟨568, true, (16457/40000)⟩, ⟨468, true, (365079/1000000)⟩, ⟨245, true, (318157/1000000)⟩, ⟨49, true, (234263/500000)⟩, ⟨79, false, (9759/20000)⟩, ⟨37, false, (36371/100000)⟩, ⟨89, true, (707909/1000000)⟩, ⟨39, true, (729863/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 84, [44, 15, 32], ⟨689, true, (78903/200000)⟩⟩, ⟨.polynomial 5, [64, 59, 8, 61, 38], ⟨36, true, (261/1250)⟩⟩, ⟨.polynomial 63, [19, 8, 60, 31, 6], ⟨68, true, (193481/1000000)⟩⟩, ⟨.polynomial 8, [65, 54, 10, 55, 45], ⟨389, true, (131181/1000000)⟩⟩, ⟨.polynomial 85, [67, 53, 13, 30, 44], ⟨357, true, (73883/500000)⟩⟩, ⟨.polynomial 86, [65, 4, 63, 5, 28], ⟨569, true, (200107/1000000)⟩⟩, ⟨.polynomial 79, [35, 55, 22, 20, 11], ⟨789, true, (73587/500000)⟩⟩, ⟨.polynomial 19, [31, 37, 13, 54, 45], ⟨589, true, (497/3125)⟩⟩]
def state76 : List Endpoint := [⟨589, true, (497/3125)⟩, ⟨789, true, (73587/500000)⟩, ⟨569, true, (200107/1000000)⟩, ⟨357, true, (73883/500000)⟩, ⟨389, true, (131181/1000000)⟩, ⟨68, true, (193481/1000000)⟩, ⟨36, true, (261/1250)⟩, ⟨689, true, (78903/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 92, [56, 24, 0, 69, 55, 37, 29], ⟨489, true, (81711/500000)⟩⟩, ⟨.polynomial 67, [35, 21, 33, 17, 16, 64, 50], ⟨279, true, (97111/500000)⟩⟩, ⟨.polynomial 68, [57, 22, 34, 66, 13, 65, 30], ⟨45, true, (233449/1000000)⟩⟩, ⟨.polynomial 26, [28, 7, 55, 18, 8, 60, 36], ⟨78, true, (7707/40000)⟩⟩, ⟨.polynomial 87, [38, 73, 36, 39, 19, 25, 53], ⟨479, true, (50819/250000)⟩⟩, ⟨.polynomial 30, [75, 28, 9, 30, 20, 57, 49], ⟨367, true, (2301/20000)⟩⟩, ⟨.polynomial 93, [77, 54, 38], ⟨359, true, (243477/1000000)⟩⟩, ⟨.polynomial 34, [13, 55, 73], ⟨369, false, (259613/500000)⟩⟩]
def state77 : List Endpoint := [⟨369, false, (259613/500000)⟩, ⟨359, true, (243477/1000000)⟩, ⟨367, true, (2301/20000)⟩, ⟨479, true, (50819/250000)⟩, ⟨78, true, (7707/40000)⟩, ⟨45, true, (233449/1000000)⟩, ⟨279, true, (97111/500000)⟩, ⟨489, true, (81711/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 37, [76, 74, 10], ⟨59, true, (386107/1000000)⟩⟩, ⟨.polynomial 72, [5, 33, 53], ⟨789, false, (312949/1000000)⟩⟩, ⟨.polynomial 90, [26, 73, 13], ⟨235, true, (421193/1000000)⟩⟩, ⟨.polynomial 73, [27, 9, 68], ⟨239, true, (467649/1000000)⟩⟩, ⟨.polynomial 45, [6, 69, 35], ⟨369, true, (362739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [64, 74, 79, 86, 10, 23, 68], ⟨456, true, (20957/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [62, 1, 80, 20, 84, 58], ⟨68, false, (93461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [63, 72, 39, 32, 86, 8], ⟨357, true, (148153/1000000)⟩⟩]
def state78 : List Endpoint := [⟨357, true, (148153/1000000)⟩, ⟨68, false, (93461/250000)⟩, ⟨456, true, (20957/125000)⟩, ⟨369, true, (362739/1000000)⟩, ⟨239, true, (467649/1000000)⟩, ⟨235, true, (421193/1000000)⟩, ⟨789, false, (312949/1000000)⟩, ⟨59, true, (386107/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨357, true, (148153/1000000)⟩, ⟨68, false, (93461/250000)⟩, ⟨456, true, (20957/125000)⟩, ⟨369, true, (362739/1000000)⟩, ⟨239, true, (467649/1000000)⟩, ⟨235, true, (421193/1000000)⟩, ⟨789, false, (312949/1000000)⟩, ⟨59, true, (386107/1000000)⟩, ⟨369, false, (259613/500000)⟩, ⟨359, true, (243477/1000000)⟩, ⟨367, true, (2301/20000)⟩, ⟨479, true, (50819/250000)⟩, ⟨78, true, (7707/40000)⟩, ⟨489, true, (81711/500000)⟩, ⟨589, true, (497/3125)⟩, ⟨789, true, (73587/500000)⟩, ⟨569, true, (200107/1000000)⟩, ⟨36, true, (261/1250)⟩, ⟨568, true, (16457/40000)⟩, ⟨468, true, (365079/1000000)⟩, ⟨79, false, (9759/20000)⟩, ⟨39, true, (729863/1000000)⟩, ⟨237, true, (180427/1000000)⟩, ⟨478, true, (31417/200000)⟩, ⟨457, true, (132157/1000000)⟩, ⟨679, true, (154689/1000000)⟩, ⟨67, true, (108059/1000000)⟩, ⟨358, true, (96007/1000000)⟩, ⟨236, false, (436849/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨89, false, (43497/50000)⟩, ⟨59, false, (7846119351/12500000000)⟩, ⟨48, false, (92631/125000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨34, false, (810501091313/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (164877927551/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2914664109/25000000000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 24, 25, 28, 31, 32, 35, 37, 39, 41, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [32, 23, 12, 50, 49, 2, 18], ⟨567, true, (38093/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [32, 17, 48, 50, 56, 6, 5], ⟨236, true, (98567/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [33, 18, 49, 51, 52, 26, 13], ⟨467, true, (5757/50000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [23, 28, 50, 29, 33, 9], ⟨689, false, (571129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [33, 4, 49, 26, 58, 21, 53], ⟨67, true, (108061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [34, 5, 50, 27, 58, 26, 12], ⟨79, true, (36467/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [35, 6, 51, 28, 49, 9, 22], ⟨679, true, (19389/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [15, 0, 46, 17, 62, 61, 60], ⟨27, true, (134213/1000000)⟩⟩]
def state79 : List Endpoint := [⟨27, true, (134213/1000000)⟩, ⟨679, true, (19389/125000)⟩, ⟨79, true, (36467/100000)⟩, ⟨67, true, (108061/1000000)⟩, ⟨689, false, (571129/1000000)⟩, ⟨467, true, (5757/50000)⟩, ⟨236, true, (98567/500000)⟩, ⟨567, true, (38093/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [16, 1, 47, 18, 50, 27, 21], ⟨478, true, (19667/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [17, 2, 48, 19, 36, 27, 23], ⟨578, true, (166469/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [6, 25, 3, 46, 27, 61, 31], ⟨37, true, (60053/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [7, 26, 4, 47, 9, 57, 15], ⟨237, true, (4521/25000)⟩⟩, ⟨.polynomial 50, [7, 22], ⟨39, true, (729961/1000000)⟩⟩, ⟨.polynomial 51, [8, 49], ⟨89, true, (707911/1000000)⟩⟩, ⟨.polynomial 52, [11, 51], ⟨124, true, (71499/100000)⟩⟩, ⟨.polynomial 1, [48, 4, 54], ⟨79, false, (243907/500000)⟩⟩]
def state80 : List Endpoint := [⟨79, false, (243907/500000)⟩, ⟨124, true, (71499/100000)⟩, ⟨89, true, (707911/1000000)⟩, ⟨39, true, (729961/1000000)⟩, ⟨237, true, (4521/25000)⟩, ⟨37, true, (60053/250000)⟩, ⟨578, true, (166469/1000000)⟩, ⟨478, true, (19667/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 77, [26, 55, 9], ⟨369, true, (181581/500000)⟩⟩, ⟨.polynomial 62, [16, 7, 53], ⟨568, true, (411841/1000000)⟩⟩, ⟨.polynomial 84, [54, 11, 33], ⟨689, true, (197643/500000)⟩⟩, ⟨.polynomial 5, [71, 66, 6, 68, 50], ⟨36, true, (104407/500000)⟩⟩, ⟨.polynomial 63, [15, 6, 67, 32, 4], ⟨68, true, (193549/1000000)⟩⟩, ⟨.polynomial 8, [72, 62, 8, 63, 56], ⟨389, true, (16399/125000)⟩⟩, ⟨.polynomial 86, [71, 3, 69, 4, 23], ⟨569, true, (100393/500000)⟩⟩, ⟨.polynomial 78, [67, 6, 66, 63, 51], ⟨169, true, (97111/1000000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (97111/1000000)⟩, ⟨569, true, (100393/500000)⟩, ⟨389, true, (16399/125000)⟩, ⟨68, true, (193549/1000000)⟩, ⟨36, true, (104407/500000)⟩, ⟨689, true, (197643/500000)⟩, ⟨568, true, (411841/1000000)⟩, ⟨369, true, (181581/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨169, true, (97111/1000000)⟩, ⟨569, true, (100393/500000)⟩, ⟨389, true, (16399/125000)⟩, ⟨68, true, (193549/1000000)⟩, ⟨36, true, (104407/500000)⟩, ⟨124, true, (71499/100000)⟩, ⟨39, true, (729961/1000000)⟩, ⟨237, true, (4521/25000)⟩, ⟨37, true, (60053/250000)⟩, ⟨478, true, (19667/125000)⟩, ⟨27, true, (134213/1000000)⟩, ⟨79, true, (36467/100000)⟩, ⟨67, true, (108061/1000000)⟩, ⟨59, true, (386107/1000000)⟩, ⟨369, false, (259613/500000)⟩, ⟨359, true, (243477/1000000)⟩, ⟨235, false, (715007/1000000)⟩, ⟨39, false, (20525641577/25000000000)⟩, ⟨35, false, (874517/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (339702079241/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 9, 11, 12, 13, 15, 16, 18, 19, 31, 32, 33, 53, 57, 58, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 67, [15, 10, 13, 7, 6, 26, 18], ⟨279, true, (48709/250000)⟩⟩, ⟨.polynomial 26, [13, 3, 20, 7, 4, 22, 15], ⟨78, true, (48179/250000)⟩⟩, ⟨.polynomial 93, [34, 19, 15], ⟨359, true, (48897/200000)⟩⟩, ⟨.polynomial 94, [7, 32, 25], ⟨13, true, (197407/500000)⟩⟩, ⟨.polynomial 95, [35, 2, 13], ⟨48, true, (110763/250000)⟩⟩, ⟨.polynomial 37, [35, 33, 6], ⟨59, true, (193393/500000)⟩⟩, ⟨.polynomial 73, [13, 5, 27], ⟨239, true, (117169/250000)⟩⟩, ⟨.polynomial 83, [32, 31, 7], ⟨129, true, (283111/1000000)⟩⟩]
def state82 : List Endpoint := [⟨129, true, (283111/1000000)⟩, ⟨239, true, (117169/250000)⟩, ⟨59, true, (193393/500000)⟩, ⟨48, true, (110763/250000)⟩, ⟨13, true, (197407/500000)⟩, ⟨359, true, (48897/200000)⟩, ⟨78, true, (48179/250000)⟩, ⟨279, true, (48709/250000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [25, 29, 19, 16, 40, 5], ⟨357, true, (18561/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [25, 0, 35, 16, 42, 15, 3], ⟨79, true, (364917/1000000)⟩⟩]
def state83 : List Endpoint := [⟨79, true, (364917/1000000)⟩, ⟨357, true, (18561/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-729961/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197407/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-110763/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-193393/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-117169/250000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-71499/100000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-283111/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-48179/250000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-364917/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (729961/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((729961/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (197407/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197407/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (110763/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((110763/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (193393/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((193393/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨239, true, (117169/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((117169/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (71499/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((71499/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (283111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((283111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (48179/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((48179/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (364917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((364917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((17547/125000),(79627/250000)), ((208249/1000000),(402553/1000000)), ((389171/500000),(174137/200000)), ((580993/1000000),(859431/1000000)), ((656433/1000000),(174137/200000)), ((154349/250000),(859431/1000000)), ((40321/250000),(32151/100000)), ((1997/5000),(598427/1000000)), ((119051/250000),(618199/1000000)), ((14239/40000),(282403/500000)), ((115333/125000),1), ((17547/125000),(416781/1000000)), ((52273/250000),(422533/1000000)), ((181619/200000),1)]

def box0 : Box := [((6503/50000),(351477/1000000)), ((81069/500000),(7039/15625)), ((769837/1000000),(874517/1000000)), ((71639/125000),(217777/250000)), ((597597/1000000),(874517/1000000)), ((23261/40000),(217777/250000)), ((129741/1000000),(365651/1000000)), ((358731/1000000),(320063/500000)), ((217721/500000),(649331/1000000)), ((80369/250000),(610559/1000000)), ((448203/500000),1), ((6503/50000),(53507/125000)), ((30597/200000),(92647/200000)), ((223967/250000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(81069/500000)⟩, ⟨1,0,false,(351477/1000000)⟩, ⟨1,2,true,(769837/1000000)⟩, ⟨1,13,true,(223967/250000)⟩, ⟨2,5,true,(23261/40000)⟩, ⟨3,3,true,(71639/125000)⟩, ⟨3,11,false,(53507/125000)⟩, ⟨4,4,true,(597597/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6503/50000),(351477/1000000)), ((81069/500000),(405841/1000000)), ((769837/1000000),(43721/50000)), ((71639/125000),(217777/250000)), ((597597/1000000),(874517/1000000)), ((608353/1000000),(861281/1000000)), ((129741/1000000),(365651/1000000)), ((358731/1000000),(320063/500000)), ((217721/500000),(649331/1000000)), ((80369/250000),(610559/1000000)), ((91109/100000),1), ((32637/250000),(53507/125000)), ((204099/1000000),(85981/200000)), ((223967/250000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(85981/200000)⟩, ⟨5,11,true,(32637/250000)⟩, ⟨6,1,false,(405841/1000000)⟩, ⟨7,5,true,(608353/1000000)⟩, ⟨8,12,true,(204099/1000000)⟩, ⟨9,2,false,(43721/50000)⟩, ⟨9,10,true,(91109/100000)⟩, ⟨10,5,false,(861281/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6503/50000),(351477/1000000)), ((81069/500000),(405841/1000000)), ((769837/1000000),(43721/50000)), ((71639/125000),(217777/250000)), ((597597/1000000),(874517/1000000)), ((608353/1000000),(861281/1000000)), ((29561/200000),(327933/1000000)), ((182733/500000),(313567/500000)), ((217721/500000),(636501/1000000)), ((5094/15625),(59589/100000)), ((91109/100000),1), ((32637/250000),(53507/125000)), ((204099/1000000),(85981/200000)), ((223967/250000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(313567/500000)⟩, ⟨12,9,true,(80747/250000)⟩, ⟨13,9,true,(5094/15625)⟩, ⟨14,7,true,(182733/500000)⟩, ⟨15,9,false,(59589/100000)⟩, ⟨16,6,true,(29561/200000)⟩, ⟨17,6,false,(327933/1000000)⟩, ⟨18,8,false,(636501/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((65283/500000),(351477/1000000)), ((81069/500000),(405841/1000000)), ((769837/1000000),(109091/125000)), ((71639/125000),(86091/100000)), ((597597/1000000),(109091/125000)), ((608353/1000000),(861281/1000000)), ((29561/200000),(327933/1000000)), ((182733/500000),(313567/500000)), ((465447/1000000),(636501/1000000)), ((5094/15625),(59589/100000)), ((91109/100000),1), ((65283/500000),(53507/125000)), ((204099/1000000),(85981/200000)), ((223967/250000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(465447/1000000)⟩, ⟨20,3,false,(861281/1000000)⟩, ⟨21,4,false,(43721/50000)⟩, ⟨22,0,true,(65283/500000)⟩, ⟨23,11,true,(65283/500000)⟩, ⟨24,2,false,(109091/125000)⟩, ⟨25,4,false,(109091/125000)⟩, ⟨26,3,false,(86091/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((130877/1000000),(161201/500000)), ((98607/500000),(405841/1000000)), ((96893/125000),(109091/125000)), ((286809/500000),(86091/100000)), ((597597/1000000),(109091/125000)), ((608353/1000000),(86091/100000)), ((29561/200000),(327933/1000000)), ((182733/500000),(313567/500000)), ((465447/1000000),(636501/1000000)), ((5094/15625),(59589/100000)), ((91109/100000),1), ((65283/500000),(208929/500000)), ((204099/1000000),(85981/200000)), ((45141/50000),1)]
def cutGroup4 : List Cut := [⟨27,5,false,(86091/100000)⟩, ⟨28,0,true,(130877/1000000)⟩, ⟨0,1,true,(98607/500000)⟩, ⟨1,0,false,(161201/500000)⟩, ⟨1,2,true,(96893/125000)⟩, ⟨1,13,true,(45141/50000)⟩, ⟨3,3,true,(286809/500000)⟩, ⟨3,11,false,(208929/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((130877/1000000),(161201/500000)), ((98607/500000),(101013/250000)), ((96893/125000),(217853/250000)), ((286809/500000),(86091/100000)), ((649129/1000000),(109091/125000)), ((77007/125000),(86091/100000)), ((29561/200000),(327933/1000000)), ((182733/500000),(313567/500000)), ((465447/1000000),(636501/1000000)), ((5094/15625),(59589/100000)), ((459563/500000),1), ((17209/125000),(208929/500000)), ((207737/1000000),(213849/500000)), ((45141/50000),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(649129/1000000)⟩, ⟨4,12,false,(213849/500000)⟩, ⟨5,11,true,(17209/125000)⟩, ⟨6,1,false,(101013/250000)⟩, ⟨7,5,true,(77007/125000)⟩, ⟨8,12,true,(207737/1000000)⟩, ⟨9,2,false,(217853/250000)⟩, ⟨9,10,true,(459563/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((130877/1000000),(161201/500000)), ((98607/500000),(101013/250000)), ((96893/125000),(217853/250000)), ((286809/500000),(86091/100000)), ((649129/1000000),(109091/125000)), ((77007/125000),(860149/1000000)), ((19541/125000),(162709/500000)), ((384633/1000000),(151883/250000)), ((465447/1000000),(636501/1000000)), ((341711/1000000),(572163/1000000)), ((459563/500000),1), ((17209/125000),(208929/500000)), ((207737/1000000),(213849/500000)), ((45141/50000),1)]
def cutGroup6 : List Cut := [⟨10,5,false,(860149/1000000)⟩, ⟨11,7,false,(151883/250000)⟩, ⟨12,9,true,(65351/200000)⟩, ⟨13,9,true,(341711/1000000)⟩, ⟨14,7,true,(384633/1000000)⟩, ⟨15,9,false,(572163/1000000)⟩, ⟨16,6,true,(19541/125000)⟩, ⟨17,6,false,(162709/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((137941/1000000),(161201/500000)), ((98607/500000),(101013/250000)), ((96893/125000),(871229/1000000)), ((286809/500000),(860149/1000000)), ((649129/1000000),(871229/1000000)), ((77007/125000),(860149/1000000)), ((19541/125000),(162709/500000)), ((384633/1000000),(151883/250000)), ((470261/1000000),(626791/1000000)), ((341711/1000000),(572163/1000000)), ((459563/500000),1), ((137941/1000000),(208929/500000)), ((207737/1000000),(213849/500000)), ((45141/50000),1)]
def cutGroup7 : List Cut := [⟨18,8,false,(626791/1000000)⟩, ⟨19,8,true,(470261/1000000)⟩, ⟨20,3,false,(860149/1000000)⟩, ⟨21,4,false,(217853/250000)⟩, ⟨22,0,true,(137941/1000000)⟩, ⟨23,11,true,(137941/1000000)⟩, ⟨24,2,false,(871229/1000000)⟩, ⟨25,4,false,(871229/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((137979/1000000),(79627/250000)), ((208249/1000000),(101013/250000)), ((389171/500000),(871229/1000000)), ((580993/1000000),(859833/1000000)), ((649129/1000000),(871229/1000000)), ((77007/125000),(859833/1000000)), ((19541/125000),(162709/500000)), ((384633/1000000),(151883/250000)), ((470261/1000000),(626791/1000000)), ((341711/1000000),(572163/1000000)), ((459563/500000),1), ((137941/1000000),(208929/500000)), ((207737/1000000),(213849/500000)), ((181619/200000),1)]
def cutGroup8 : List Cut := [⟨26,3,false,(859833/1000000)⟩, ⟨27,5,false,(859833/1000000)⟩, ⟨28,0,true,(137979/1000000)⟩, ⟨0,1,true,(208249/1000000)⟩, ⟨1,0,false,(79627/250000)⟩, ⟨1,2,true,(389171/500000)⟩, ⟨1,13,true,(181619/200000)⟩, ⟨3,3,true,(580993/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((137979/1000000),(79627/250000)), ((208249/1000000),(402553/1000000)), ((389171/500000),(435377/500000)), ((580993/1000000),(859833/1000000)), ((656433/1000000),(871229/1000000)), ((154349/250000),(859833/1000000)), ((19541/125000),(162709/500000)), ((384633/1000000),(151883/250000)), ((470261/1000000),(626791/1000000)), ((341711/1000000),(572163/1000000)), ((459563/500000),1), ((5611/40000),(416781/1000000)), ((52273/250000),(422533/1000000)), ((181619/200000),1)]
def cutGroup9 : List Cut := [⟨3,11,false,(416781/1000000)⟩, ⟨4,4,true,(656433/1000000)⟩, ⟨4,12,false,(422533/1000000)⟩, ⟨5,11,true,(5611/40000)⟩, ⟨6,1,false,(402553/1000000)⟩, ⟨7,5,true,(154349/250000)⟩, ⟨8,12,true,(52273/250000)⟩, ⟨9,2,false,(435377/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((137979/1000000),(79627/250000)), ((208249/1000000),(402553/1000000)), ((389171/500000),(435377/500000)), ((580993/1000000),(859833/1000000)), ((656433/1000000),(871229/1000000)), ((154349/250000),(429773/500000)), ((40321/250000),(32151/100000)), ((1997/5000),(598427/1000000)), ((470261/1000000),(626791/1000000)), ((14239/40000),(282403/500000)), ((115333/125000),1), ((5611/40000),(416781/1000000)), ((52273/250000),(422533/1000000)), ((181619/200000),1)]
def cutGroup10 : List Cut := [⟨9,10,true,(115333/125000)⟩, ⟨10,5,false,(429773/500000)⟩, ⟨11,7,false,(598427/1000000)⟩, ⟨13,9,true,(14239/40000)⟩, ⟨14,7,true,(1997/5000)⟩, ⟨15,9,false,(282403/500000)⟩, ⟨16,6,true,(40321/250000)⟩, ⟨17,6,false,(32151/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((17547/125000),(79627/250000)), ((208249/1000000),(402553/1000000)), ((389171/500000),(174137/200000)), ((580993/1000000),(429773/500000)), ((656433/1000000),(174137/200000)), ((154349/250000),(429773/500000)), ((40321/250000),(32151/100000)), ((1997/5000),(598427/1000000)), ((119051/250000),(618199/1000000)), ((14239/40000),(282403/500000)), ((115333/125000),1), ((17547/125000),(416781/1000000)), ((52273/250000),(422533/1000000)), ((181619/200000),1)]
def cutGroup11 : List Cut := [⟨18,8,false,(618199/1000000)⟩, ⟨19,8,true,(119051/250000)⟩, ⟨20,3,false,(429773/500000)⟩, ⟨21,4,false,(435377/500000)⟩, ⟨22,0,true,(17547/125000)⟩, ⟨23,11,true,(17547/125000)⟩, ⟨24,2,false,(174137/200000)⟩, ⟨25,4,false,(174137/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,3,false,(859431/1000000)⟩, ⟨27,5,false,(859431/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  exact coordinate_bounds p hbox hs hstate83


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-90418461673/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-19905776373/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-88347327457/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-218885334909/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-20544903/312500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-188770636971/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6847150799/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3338180347/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-11119456193/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-383878362857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-7419228529/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-45934808557/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-134235329031/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-604489277/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6908046453/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-67332489777/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((552942389/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (35712661911/62500000000)⟩, ⟨369, false, (165752841/312500000)⟩, ⟨139, false, (18562429619/31250000000)⟩, ⟨358, false, (272467354929/1000000000000)⟩, ⟨129, false, (20986221569/50000000000)⟩, ⟨125, false, (201220038223/250000000000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨239, false, (165609/250000)⟩, ⟨238, false, (69022684629/250000000000)⟩, ⟨123, false, (142329508479/250000000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨234, false, (142329508479/250000000000)⟩, ⟨89, false, (107453/125000)⟩, ⟨79, false, (121584667767/250000000000)⟩, ⟨59, false, (71090152629/125000000000)⟩, ⟨58, false, (107453/125000)⟩, ⟨15, false, (25042816107/40000000000)⟩, ⟨49, false, (191873627559/250000000000)⟩, ⟨48, false, (143811/200000)⟩, ⟨45, false, (570388460839/1000000000000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨13, false, (25042816107/40000000000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨29, false, (5111459873/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (140569/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (122314253/1250000000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (38578726061/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (2339/10000)⟩, ⟨356, true, (383878362857/1000000000000)⟩, ⟨135, true, (673569626221/1000000000000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (171946668549/1000000000000)⟩, ⟨134, true, (117140090789/200000000000)⟩, ⟨345, true, (25863/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (15154875277/31250000000)⟩, ⟨249, true, (105073440417/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (750450633/5000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (543223307683/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (37361/125000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (22349177771/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (35712661911/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((35712661911/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (165752841/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((165752841/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (18562429619/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((18562429619/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (272467354929/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((272467354929/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (20986221569/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((20986221569/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (201220038223/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((201220038223/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (859431/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((859431/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (165609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((165609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (69022684629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((69022684629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (142329508479/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((142329508479/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (165609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((165609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (142329508479/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((142329508479/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (107453/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((107453/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (121584667767/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((121584667767/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (71090152629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((71090152629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (107453/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((107453/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (25042816107/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((25042816107/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (191873627559/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((191873627559/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (143811/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((143811/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (570388460839/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((570388460839/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (3155371933/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((3155371933/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (25042816107/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((25042816107/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174137/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174137/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (157896308451/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((157896308451/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5111459873/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5111459873/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (140569/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-140569/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,8) false (122314253/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-122314253/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (38578726061/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-38578726061/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (2339/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-2339/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,6) true (383878362857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-383878362857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (673569626221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-673569626221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (377803479861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-377803479861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (171946668549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-171946668549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (117140090789/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-117140090789/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25863/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25863/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (15154875277/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-15154875277/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (105073440417/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-105073440417/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (750450633/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-750450633/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (543223307683/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-543223307683/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (37361/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-37361/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (2023748151/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-2023748151/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (184878252057/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-184878252057/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (22349177771/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-22349177771/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (1,[457, 239]), (-1,[257, 349]), (-1,[247, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 6
def clause : Clause := [[(1,[35, 467]), (-1,[356, 47]), (-1,[56, 347]), (-1,[36, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(-1,[23]), (-1,[39]), (1,[29]), (1,[239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(1,[236, 169]), (-1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 9 5 6 7 8
def clause : Clause := [[(-1,[567, 389]), (-1,[678, 359]), (1,[578, 369]), (-1,[568, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (-1,[379]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 8 0 5 6 9
def clause : Clause := [[(-1,[56, 789]), (1,[569, 78]), (-1,[69, 578]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 63, 35], ⟨36, false, (6809/15625)⟩⟩, ⟨.polynomial 1, [61, 53, 41], ⟨123, true, (33609/100000)⟩⟩, ⟨.polynomial 1, [11, 54, 42], ⟨236, false, (383319/1000000)⟩⟩, ⟨.polynomial 2, [81, 70, 78, 77, 23], ⟨25, true, (35943/125000)⟩⟩, ⟨.polynomial 3, [78, 67, 76, 73, 18], ⟨36, true, (117207/500000)⟩⟩, ⟨.polynomial 3, [79, 68, 77, 74, 4], ⟨59, true, (305929/1000000)⟩⟩, ⟨.polynomial 4, [75, 67, 74, 69, 20], ⟨68, true, (50579/250000)⟩⟩, ⟨.polynomial 5, [81, 52, 80, 55, 30], ⟨358, true, (13541/125000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (13541/125000)⟩, ⟨68, true, (50579/250000)⟩, ⟨59, true, (305929/1000000)⟩, ⟨36, true, (117207/500000)⟩, ⟨25, true, (35943/125000)⟩, ⟨236, false, (383319/1000000)⟩, ⟨123, true, (33609/100000)⟩, ⟨36, false, (6809/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [81, 52, 80, 53, 31], ⟨389, true, (143733/1000000)⟩⟩, ⟨.polynomial 7, [52, 42, 50, 48, 11], ⟨357, true, (142079/1000000)⟩⟩, ⟨.polynomial 8, [6, 0, 84, 63, 20], ⟨57, true, (165493/1000000)⟩⟩, ⟨.polynomial 9, [79, 41, 5, 42, 30], ⟨589, true, (138451/1000000)⟩⟩, ⟨.polynomial 10, [69, 52, 64, 59, 21], ⟨146, true, (209043/1000000)⟩⟩, ⟨.polynomial 11, [67, 53, 65, 56, 22], ⟨156, true, (189249/1000000)⟩⟩, ⟨.polynomial 12, [71, 41, 64, 46, 19], ⟨149, true, (64457/500000)⟩⟩, ⟨.polynomial 13, [90, 45, 9, 70, 32], ⟨259, true, (121611/500000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (121611/500000)⟩, ⟨149, true, (64457/500000)⟩, ⟨156, true, (189249/1000000)⟩, ⟨146, true, (209043/1000000)⟩, ⟨589, true, (138451/1000000)⟩, ⟨57, true, (165493/1000000)⟩, ⟨357, true, (142079/1000000)⟩, ⟨389, true, (143733/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [88, 46, 10, 60, 33], ⟨359, true, (234689/1000000)⟩⟩, ⟨.polynomial 15, [15, 86, 57, 13, 69, 91, 33], ⟨236, true, (202489/1000000)⟩⟩, ⟨.polynomial 16, [70, 7, 44, 14, 69, 87, 34], ⟨267, true, (5437/50000)⟩⟩, ⟨.polynomial 17, [44, 93, 53, 88, 55, 8, 34], ⟨367, true, (21781/200000)⟩⟩, ⟨.polynomial 18, [78, 86, 52, 97, 77, 89, 25], ⟨46, true, (128667/1000000)⟩⟩, ⟨.polynomial 19, [60, 5, 54, 75, 58, 74, 31], ⟨179, true, (70699/500000)⟩⟩, ⟨.polynomial 20, [91, 59, 85, 65, 16, 62, 43], ⟨569, true, (2921/15625)⟩⟩, ⟨.polynomial 21, [94, 56, 88, 67, 93, 60, 43], ⟨147, true, (197023/1000000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (197023/1000000)⟩, ⟨569, true, (2921/15625)⟩, ⟨179, true, (70699/500000)⟩, ⟨46, true, (128667/1000000)⟩, ⟨367, true, (21781/200000)⟩, ⟨267, true, (5437/50000)⟩, ⟨236, true, (202489/1000000)⟩, ⟨359, true, (234689/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [88, 15, 49, 96, 17, 57, 25], ⟨78, true, (91179/500000)⟩⟩, ⟨.polynomial 23, [83, 58, 78, 69, 81, 8, 32], ⟨457, true, (125157/1000000)⟩⟩, ⟨.polynomial 24, [55, 17, 51, 70, 54, 59, 27], ⟨478, true, (140363/1000000)⟩⟩, ⟨.polynomial 25, [69, 97, 96, 73, 22, 1, 49], ⟨467, true, (11633/125000)⟩⟩, ⟨.polynomial 26, [11, 98, 22, 74, 100, 2, 50], ⟨479, true, (185243/1000000)⟩⟩, ⟨.polynomial 27, [14, 10, 79, 1, 84, 55, 35], ⟨679, true, (103373/1000000)⟩⟩, ⟨.polynomial 28, [63, 23, 92, 66, 102, 55, 30], ⟨37, true, (9683/50000)⟩⟩, ⟨.polynomial 29, [109, 55, 103], ⟨239, true, (378083/1000000)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (378083/1000000)⟩, ⟨37, true, (9683/50000)⟩, ⟨679, true, (103373/1000000)⟩, ⟨479, true, (185243/1000000)⟩, ⟨467, true, (11633/125000)⟩, ⟨478, true, (140363/1000000)⟩, ⟨457, true, (125157/1000000)⟩, ⟨78, true, (91179/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [106, 52, 26], ⟨359, true, (118833/500000)⟩⟩, ⟨.polynomial 31, [28, 53, 96], ⟨369, false, (240181/500000)⟩⟩, ⟨.polynomial 32, [13, 100, 21], ⟨14, true, (43071/100000)⟩⟩, ⟨.polynomial 33, [104, 101, 21], ⟨15, true, (375249/1000000)⟩⟩, ⟨.polynomial 34, [105, 99, 13], ⟨59, true, (23309/62500)⟩⟩, ⟨.polynomial 35, [101, 100, 7], ⟨79, true, (289373/1000000)⟩⟩, ⟨.polynomial 36, [31, 101, 50], ⟨689, false, (141077/250000)⟩⟩, ⟨.polynomial 37, [21, 91, 79], ⟨123, true, (388489/1000000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (388489/1000000)⟩, ⟨689, false, (141077/250000)⟩, ⟨79, true, (289373/1000000)⟩, ⟨59, true, (23309/62500)⟩, ⟨15, true, (375249/1000000)⟩, ⟨14, true, (43071/100000)⟩, ⟨369, false, (240181/500000)⟩, ⟨359, true, (118833/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨123, true, (388489/1000000)⟩, ⟨689, false, (141077/250000)⟩, ⟨79, true, (289373/1000000)⟩, ⟨59, true, (23309/62500)⟩, ⟨15, true, (375249/1000000)⟩, ⟨14, true, (43071/100000)⟩, ⟨369, false, (240181/500000)⟩, ⟨359, true, (118833/500000)⟩, ⟨239, true, (378083/1000000)⟩, ⟨37, true, (9683/50000)⟩, ⟨679, true, (103373/1000000)⟩, ⟨479, true, (185243/1000000)⟩, ⟨467, true, (11633/125000)⟩, ⟨478, true, (140363/1000000)⟩, ⟨457, true, (125157/1000000)⟩, ⟨78, true, (91179/500000)⟩, ⟨147, true, (197023/1000000)⟩, ⟨569, true, (2921/15625)⟩, ⟨179, true, (70699/500000)⟩, ⟨46, true, (128667/1000000)⟩, ⟨367, true, (21781/200000)⟩, ⟨267, true, (5437/50000)⟩, ⟨236, true, (202489/1000000)⟩, ⟨149, true, (64457/500000)⟩, ⟨156, true, (189249/1000000)⟩, ⟨589, true, (138451/1000000)⟩, ⟨389, true, (143733/1000000)⟩, ⟨358, true, (13541/125000)⟩, ⟨36, true, (117207/500000)⟩, ⟨236, false, (383319/1000000)⟩, ⟨358, false, (272467354929/1000000000000)⟩, ⟨129, false, (20986221569/50000000000)⟩, ⟨125, false, (201220038223/250000000000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨239, false, (165609/250000)⟩, ⟨238, false, (69022684629/250000000000)⟩, ⟨123, false, (142329508479/250000000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨234, false, (142329508479/250000000000)⟩, ⟨89, false, (107453/125000)⟩, ⟨79, false, (121584667767/250000000000)⟩, ⟨59, false, (71090152629/125000000000)⟩, ⟨15, false, (25042816107/40000000000)⟩, ⟨49, false, (191873627559/250000000000)⟩, ⟨48, false, (143811/200000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨13, false, (25042816107/40000000000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨29, false, (5111459873/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (140569/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (38578726061/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (673569626221/1000000000000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (171946668549/1000000000000)⟩, ⟨134, true, (117140090789/200000000000)⟩, ⟨345, true, (25863/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (105073440417/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (543223307683/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (22349177771/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 31, 32, 35, 37, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 70, 72, 73, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 99, 101, 103, 106, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [70, 68, 14], ⟨245, true, (311157/1000000)⟩⟩, ⟨.polynomial 39, [68, 22, 52], ⟨127, true, (14737/50000)⟩⟩, ⟨.polynomial 40, [59, 57, 20], ⟨139, true, (163699/500000)⟩⟩, ⟨.polynomial 41, [23, 58, 13], ⟨369, true, (152639/500000)⟩⟩, ⟨.polynomial 42, [16, 17, 54], ⟨468, true, (326427/1000000)⟩⟩, ⟨.polynomial 43, [8, 45], ⟨579, true, (48911/250000)⟩⟩, ⟨.polynomial 44, [4, 37], ⟨279, true, (173811/1000000)⟩⟩, ⟨.polynomial 45, [2, 8], ⟨489, true, (146363/1000000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (146363/1000000)⟩, ⟨279, true, (173811/1000000)⟩, ⟨579, true, (48911/250000)⟩, ⟨468, true, (326427/1000000)⟩, ⟨369, true, (152639/500000)⟩, ⟨139, true, (163699/500000)⟩, ⟨127, true, (14737/50000)⟩, ⟨245, true, (311157/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [56, 70, 85, 17, 12, 67, 62], ⟨157, true, (63617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [54, 64, 11, 18, 89, 16], ⟨357, true, (3553/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 65, 12, 19, 85, 37, 35], ⟨578, true, (165619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [56, 66, 13, 20, 83, 37], ⟨789, true, (131391/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [54, 36, 86, 88, 94, 80, 10], ⟨267, true, (64317/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [54, 30, 86, 89, 90, 27, 24], ⟨467, true, (56671/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [55, 31, 87, 90, 53, 39], ⟨689, false, (111169/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 3, 17, 30, 99, 86, 23], ⟨237, true, (38369/250000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (38369/250000)⟩, ⟨689, false, (111169/200000)⟩, ⟨467, true, (56671/500000)⟩, ⟨267, true, (64317/500000)⟩, ⟨789, true, (131391/1000000)⟩, ⟨578, true, (165619/1000000)⟩, ⟨357, true, (3553/25000)⟩, ⟨157, true, (63617/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 6, 84, 0, 99, 44, 92], ⟨67, true, (112853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [54, 7, 85, 1, 98, 95, 20], ⟨79, true, (359027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [55, 8, 86, 2, 53, 48], ⟨378, false, (236491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 9, 87, 3, 85, 16, 71], ⟨179, true, (41453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 10, 88, 4, 85, 16, 37], ⟨679, true, (144567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 79, 88, 43, 90, 81, 44], ⟨469, true, (58583/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, true⟩, [58, 80, 89, 44, 88, 19], ⟨169, true, (99057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [57, 78, 16, 7, 22, 87, 76], ⟨457, true, (26631/200000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (26631/200000)⟩, ⟨169, true, (99057/1000000)⟩, ⟨469, true, (58583/250000)⟩, ⟨679, true, (144567/1000000)⟩, ⟨179, true, (41453/250000)⟩, ⟨378, false, (236491/1000000)⟩, ⟨79, true, (359027/1000000)⟩, ⟨67, true, (112853/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨457, true, (26631/200000)⟩, ⟨169, true, (99057/1000000)⟩, ⟨469, true, (58583/250000)⟩, ⟨679, true, (144567/1000000)⟩, ⟨179, true, (41453/250000)⟩, ⟨378, false, (236491/1000000)⟩, ⟨79, true, (359027/1000000)⟩, ⟨67, true, (112853/1000000)⟩, ⟨689, false, (111169/200000)⟩, ⟨467, true, (56671/500000)⟩, ⟨267, true, (64317/500000)⟩, ⟨789, true, (131391/1000000)⟩, ⟨578, true, (165619/1000000)⟩, ⟨157, true, (63617/250000)⟩, ⟨489, true, (146363/1000000)⟩, ⟨579, true, (48911/250000)⟩, ⟨468, true, (326427/1000000)⟩, ⟨127, true, (14737/50000)⟩, ⟨123, true, (388489/1000000)⟩, ⟨59, true, (23309/62500)⟩, ⟨14, true, (43071/100000)⟩, ⟨369, false, (240181/500000)⟩, ⟨239, true, (378083/1000000)⟩, ⟨78, true, (91179/500000)⟩, ⟨147, true, (197023/1000000)⟩, ⟨46, true, (128667/1000000)⟩, ⟨367, true, (21781/200000)⟩, ⟨236, true, (202489/1000000)⟩, ⟨156, true, (189249/1000000)⟩, ⟨358, true, (13541/125000)⟩, ⟨36, true, (117207/500000)⟩, ⟨236, false, (383319/1000000)⟩, ⟨129, false, (20986221569/50000000000)⟩, ⟨125, false, (201220038223/250000000000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨239, false, (165609/250000)⟩, ⟨123, false, (142329508479/250000000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨234, false, (142329508479/250000000000)⟩, ⟨89, false, (107453/125000)⟩, ⟨59, false, (71090152629/125000000000)⟩, ⟨15, false, (25042816107/40000000000)⟩, ⟨49, false, (191873627559/250000000000)⟩, ⟨48, false, (143811/200000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨13, false, (25042816107/40000000000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨29, false, (5111459873/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (140569/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (38578726061/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (673569626221/1000000000000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117140090789/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 22, 24, 27, 29, 30, 32, 39, 40, 43, 44, 46, 48, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 91, 92, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [34, 24, 17, 65, 66, 60, 55], ⟨378, true, (49817/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [33, 2, 63, 64, 65, 14, 16], ⟨567, true, (947/6250)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [23, 5, 56, 28, 78, 77, 76], ⟨27, true, (2112/15625)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, false⟩, [24, 6, 57, 29, 38, 65], ⟨279, false, (365997/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [25, 7, 58, 30, 64, 20, 18], ⟨478, true, (15029/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [13, 16, 8, 54, 35, 77, 76], ⟨37, true, (248759/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [14, 17, 9, 55, 33, 72, 28], ⟨237, true, (166579/1000000)⟩⟩, ⟨.polynomial 46, [14, 33], ⟨39, true, (22769/31250)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (22769/31250)⟩, ⟨237, true, (166579/1000000)⟩, ⟨37, true, (248759/1000000)⟩, ⟨478, true, (15029/100000)⟩, ⟨279, false, (365997/1000000)⟩, ⟨27, true, (2112/15625)⟩, ⟨567, true, (947/6250)⟩, ⟨378, true, (49817/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [52, 15], ⟨367, false, (188073/1000000)⟩⟩, ⟨.polynomial 47, [16, 58], ⟨89, true, (712703/1000000)⟩⟩, ⟨.polynomial 48, [19, 60], ⟨124, true, (89149/125000)⟩⟩, ⟨.polynomial 49, [55, 17, 65], ⟨37, false, (355749/1000000)⟩⟩, ⟨.polynomial 49, [56, 6, 66], ⟨79, false, (466017/1000000)⟩⟩, ⟨.polynomial 50, [38, 80, 15], ⟨49, true, (455999/1000000)⟩⟩, ⟨.polynomial 51, [82, 21, 64], ⟨17, true, (298853/1000000)⟩⟩, ⟨.polynomial 52, [80, 79, 15], ⟨245, true, (63831/200000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (63831/200000)⟩, ⟨17, true, (298853/1000000)⟩, ⟨49, true, (455999/1000000)⟩, ⟨79, false, (466017/1000000)⟩, ⟨37, false, (355749/1000000)⟩, ⟨124, true, (89149/125000)⟩, ⟨89, true, (712703/1000000)⟩, ⟨367, false, (188073/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [79, 26, 66], ⟨127, true, (157317/500000)⟩⟩, ⟨.polynomial 54, [73, 71, 21], ⟨139, true, (87953/250000)⟩⟩, ⟨.polynomial 55, [44, 72, 21], ⟨369, true, (43309/125000)⟩⟩, ⟨.polynomial 56, [28, 14, 68], ⟨468, true, (44579/125000)⟩⟩, ⟨.polynomial 57, [18, 32, 69], ⟨568, true, (410139/1000000)⟩⟩, ⟨.polynomial 2, [97, 40, 95, 94, 65], ⟨25, true, (7459/25000)⟩⟩, ⟨.polynomial 58, [19, 89, 96, 29, 9], ⟨26, true, (47269/500000)⟩⟩, ⟨.polynomial 3, [96, 90, 15, 92, 63], ⟨36, true, (120037/500000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (120037/500000)⟩, ⟨26, true, (47269/500000)⟩, ⟨25, true, (7459/25000)⟩, ⟨568, true, (410139/1000000)⟩, ⟨468, true, (44579/125000)⟩, ⟨369, true, (43309/125000)⟩, ⟨139, true, (87953/250000)⟩, ⟨127, true, (157317/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [31, 14, 91, 47, 11], ⟨68, true, (208983/1000000)⟩⟩, ⟨.polynomial 6, [97, 84, 17, 85, 72], ⟨389, true, (14781/100000)⟩⟩, ⟨.polynomial 60, [44, 86, 92, 87, 64], ⟨138, true, (159137/1000000)⟩⟩, ⟨.polynomial 10, [16, 84, 90, 88, 63], ⟨146, true, (106089/500000)⟩⟩, ⟨.polynomial 61, [91, 9, 90, 85, 59], ⟨169, true, (106623/1000000)⟩⟩, ⟨.polynomial 62, [14, 83, 35, 85, 17], ⟨179, true, (171983/1000000)⟩⟩, ⟨.polynomial 63, [24, 79, 37, 29, 21], ⟨78, true, (182793/1000000)⟩⟩, ⟨.polynomial 64, [0, 85, 37, 30, 19], ⟨789, true, (148337/1000000)⟩⟩]
def state11 : List Endpoint := [⟨789, true, (148337/1000000)⟩, ⟨78, true, (182793/1000000)⟩, ⟨179, true, (171983/1000000)⟩, ⟨169, true, (106623/1000000)⟩, ⟨146, true, (106089/500000)⟩, ⟨138, true, (159137/1000000)⟩, ⟨389, true, (14781/100000)⟩, ⟨68, true, (208983/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨789, true, (148337/1000000)⟩, ⟨179, true, (171983/1000000)⟩, ⟨169, true, (106623/1000000)⟩, ⟨146, true, (106089/500000)⟩, ⟨138, true, (159137/1000000)⟩, ⟨389, true, (14781/100000)⟩, ⟨68, true, (208983/1000000)⟩, ⟨36, true, (120037/500000)⟩, ⟨26, true, (47269/500000)⟩, ⟨25, true, (7459/25000)⟩, ⟨568, true, (410139/1000000)⟩, ⟨468, true, (44579/125000)⟩, ⟨139, true, (87953/250000)⟩, ⟨127, true, (157317/500000)⟩, ⟨245, true, (63831/200000)⟩, ⟨17, true, (298853/1000000)⟩, ⟨49, true, (455999/1000000)⟩, ⟨79, false, (466017/1000000)⟩, ⟨124, true, (89149/125000)⟩, ⟨39, true, (22769/31250)⟩, ⟨237, true, (166579/1000000)⟩, ⟨37, true, (248759/1000000)⟩, ⟨279, false, (365997/1000000)⟩, ⟨27, true, (2112/15625)⟩, ⟨567, true, (947/6250)⟩, ⟨679, true, (144567/1000000)⟩, ⟨378, false, (236491/1000000)⟩, ⟨79, true, (359027/1000000)⟩, ⟨67, true, (112853/1000000)⟩, ⟨467, true, (56671/500000)⟩, ⟨123, true, (388489/1000000)⟩, ⟨59, true, (23309/62500)⟩, ⟨14, true, (43071/100000)⟩, ⟨369, false, (240181/500000)⟩, ⟨156, true, (189249/1000000)⟩, ⟨358, true, (13541/125000)⟩, ⟨125, false, (201220038223/250000000000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨239, false, (165609/250000)⟩, ⟨235, false, (165609/250000)⟩, ⟨89, false, (107453/125000)⟩, ⟨15, false, (25042816107/40000000000)⟩, ⟨49, false, (191873627559/250000000000)⟩, ⟨48, false, (143811/200000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨13, false, (25042816107/40000000000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨29, false, (5111459873/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (140569/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (673569626221/1000000000000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 29, 30, 35, 37, 38, 39, 41, 50, 51, 52, 53, 60, 61, 65, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 108] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [19, 52, 31, 58, 42], ⟨359, true, (271871/1000000)⟩⟩, ⟨.polynomial 15, [31, 68, 57, 10, 62, 71, 42], ⟨236, true, (211879/1000000)⟩⟩, ⟨.polynomial 18, [16, 68, 55, 10, 20, 69, 38], ⟨46, true, (135793/1000000)⟩⟩, ⟨.polynomial 65, [2, 26, 34, 23, 22, 65, 49], ⟨279, true, (95691/500000)⟩⟩, ⟨.polynomial 66, [56, 27, 35, 67, 20, 66, 26], ⟨45, true, (244981/1000000)⟩⟩, ⟨.polynomial 20, [72, 17, 70, 62, 36, 61, 50], ⟨569, true, (41543/200000)⟩⟩, ⟨.polynomial 21, [38, 60, 21, 64, 74, 18, 50], ⟨147, true, (57467/250000)⟩⟩, ⟨.polynomial 22, [35, 12, 56, 26, 13, 61, 40], ⟨78, true, (108123/500000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (108123/500000)⟩, ⟨147, true, (57467/250000)⟩, ⟨569, true, (41543/200000)⟩, ⟨45, true, (244981/1000000)⟩, ⟨279, true, (95691/500000)⟩, ⟨46, true, (135793/1000000)⟩, ⟨236, true, (211879/1000000)⟩, ⟨359, true, (271871/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [22, 62, 70, 66, 71, 7, 46], ⟨457, true, (68007/500000)⟩⟩, ⟨.polynomial 24, [38, 14, 58, 67, 20, 63, 42], ⟨478, true, (35413/200000)⟩⟩, ⟨.polynomial 67, [34, 15, 59, 9, 20, 64, 43], ⟨578, true, (178663/1000000)⟩⟩, ⟨.polynomial 68, [80, 36, 16, 39, 30, 60, 51], ⟨367, true, (30003/250000)⟩⟩, ⟨.polynomial 69, [20, 77, 72], ⟨29, true, (140269/500000)⟩⟩, ⟨.polynomial 30, [83, 57, 44], ⟨359, true, (304681/1000000)⟩⟩, ⟨.polynomial 70, [21, 80, 70], ⟨13, true, (213037/500000)⟩⟩, ⟨.polynomial 31, [22, 59, 80], ⟨369, false, (237351/500000)⟩⟩]
def state13 : List Endpoint := [⟨369, false, (237351/500000)⟩, ⟨13, true, (213037/500000)⟩, ⟨359, true, (304681/1000000)⟩, ⟨29, true, (140269/500000)⟩, ⟨367, true, (30003/250000)⟩, ⟨578, true, (178663/1000000)⟩, ⟨478, true, (35413/200000)⟩, ⟨457, true, (68007/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [13, 82, 19], ⟨14, true, (440971/1000000)⟩⟩, ⟨.polynomial 34, [84, 82, 11], ⟨59, true, (78743/200000)⟩⟩, ⟨.polynomial 71, [10, 45, 18], ⟨89, true, (72361/100000)⟩⟩, ⟨.polynomial 71, [11, 46, 59], ⟨789, false, (284351/1000000)⟩⟩, ⟨.polynomial 72, [40, 16, 74], ⟨239, true, (450961/1000000)⟩⟩, ⟨.polynomial 38, [84, 83, 12], ⟨245, true, (161007/500000)⟩⟩, ⟨.polynomial 73, [83, 82, 24], ⟨129, true, (292623/1000000)⟩⟩, ⟨.polynomial 40, [78, 77, 24], ⟨139, true, (357983/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (357983/1000000)⟩, ⟨129, true, (292623/1000000)⟩, ⟨245, true, (161007/500000)⟩, ⟨239, true, (450961/1000000)⟩, ⟨789, false, (284351/1000000)⟩, ⟨89, true, (72361/100000)⟩, ⟨59, true, (78743/200000)⟩, ⟨14, true, (440971/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨139, true, (357983/1000000)⟩, ⟨129, true, (292623/1000000)⟩, ⟨245, true, (161007/500000)⟩, ⟨239, true, (450961/1000000)⟩, ⟨789, false, (284351/1000000)⟩, ⟨89, true, (72361/100000)⟩, ⟨59, true, (78743/200000)⟩, ⟨14, true, (440971/1000000)⟩, ⟨369, false, (237351/500000)⟩, ⟨13, true, (213037/500000)⟩, ⟨359, true, (304681/1000000)⟩, ⟨29, true, (140269/500000)⟩, ⟨367, true, (30003/250000)⟩, ⟨578, true, (178663/1000000)⟩, ⟨478, true, (35413/200000)⟩, ⟨78, true, (108123/500000)⟩, ⟨147, true, (57467/250000)⟩, ⟨45, true, (244981/1000000)⟩, ⟨236, true, (211879/1000000)⟩, ⟨138, true, (159137/1000000)⟩, ⟨389, true, (14781/100000)⟩, ⟨36, true, (120037/500000)⟩, ⟨26, true, (47269/500000)⟩, ⟨127, true, (157317/500000)⟩, ⟨79, false, (466017/1000000)⟩, ⟨39, true, (22769/31250)⟩, ⟨37, true, (248759/1000000)⟩, ⟨27, true, (2112/15625)⟩, ⟨567, true, (947/6250)⟩, ⟨679, true, (144567/1000000)⟩, ⟨378, false, (236491/1000000)⟩, ⟨79, true, (359027/1000000)⟩, ⟨67, true, (112853/1000000)⟩, ⟨156, true, (189249/1000000)⟩, ⟨358, true, (13541/125000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨89, false, (107453/125000)⟩, ⟨15, false, (25042816107/40000000000)⟩, ⟨48, false, (143811/200000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨29, false, (5111459873/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 22, 28, 29, 31, 32, 37, 41, 43, 45, 47, 48, 49, 50, 51, 52, 58, 59, 61, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [12, 48, 29], ⟨369, true, (357579/1000000)⟩⟩, ⟨.polynomial 74, [31, 49, 5], ⟨389, false, (213921/500000)⟩⟩, ⟨.polynomial 75, [30, 15, 46], ⟨568, true, (423183/1000000)⟩⟩, ⟨.polynomial 76, [13, 1], ⟨589, true, (22157/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [47, 56, 61, 26, 21, 6, 51], ⟨456, true, (179649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [45, 4, 62, 26, 11, 15], ⟨569, true, (52341/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [46, 54, 37, 32, 67, 43], ⟨78, false, (40127/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [47, 55, 38, 33, 69, 17], ⟨357, true, (178969/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (178969/1000000)⟩, ⟨78, false, (40127/125000)⟩, ⟨569, true, (52341/250000)⟩, ⟨456, true, (179649/1000000)⟩, ⟨589, true, (22157/125000)⟩, ⟨568, true, (423183/1000000)⟩, ⟨389, false, (213921/500000)⟩, ⟨369, true, (357579/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [48, 56, 39, 34, 13, 28], ⟨789, true, (74503/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [48, 23, 24, 69, 68, 4, 6], ⟨567, true, (161763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 43, 68, 69, 37, 64, 33], ⟨267, true, (138669/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [35, 40, 68, 43, 38, 22], ⟨26, true, (94911/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [36, 41, 69, 44, 49, 16], ⟨689, false, (10733/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [50, 4, 44, 28, 76, 69, 16], ⟨237, true, (22881/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 6, 68, 0, 2, 35, 73], ⟨67, true, (28541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 7, 69, 1, 26, 40, 21], ⟨79, true, (93679/250000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (93679/250000)⟩, ⟨67, true, (28541/250000)⟩, ⟨237, true, (22881/125000)⟩, ⟨689, false, (10733/20000)⟩, ⟨26, true, (94911/1000000)⟩, ⟨267, true, (138669/1000000)⟩, ⟨567, true, (161763/1000000)⟩, ⟨789, true, (74503/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 8, 70, 2, 17, 16, 62], ⟨179, true, (46033/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [53, 9, 71, 3, 69, 16, 11], ⟨679, true, (81149/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 34, 41, 73, 74, 69, 37], ⟨378, true, (25039/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [27, 1, 67, 31, 82, 7, 30], ⟨27, true, (70393/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 2, 68, 32, 54, 17, 16], ⟨578, true, (93719/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 12, 3, 65, 42, 82, 46], ⟨37, true, (66009/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 13, 4, 66, 40, 78, 25], ⟨237, true, (188041/1000000)⟩⟩, ⟨.polynomial 46, [8, 35], ⟨39, true, (370513/500000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (370513/500000)⟩, ⟨237, true, (188041/1000000)⟩, ⟨37, true, (66009/250000)⟩, ⟨578, true, (93719/500000)⟩, ⟨27, true, (70393/500000)⟩, ⟨378, true, (25039/250000)⟩, ⟨679, true, (81149/500000)⟩, ⟨179, true, (46033/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨39, true, (370513/500000)⟩, ⟨237, true, (188041/1000000)⟩, ⟨37, true, (66009/250000)⟩, ⟨578, true, (93719/500000)⟩, ⟨27, true, (70393/500000)⟩, ⟨378, true, (25039/250000)⟩, ⟨179, true, (46033/250000)⟩, ⟨79, true, (93679/250000)⟩, ⟨67, true, (28541/250000)⟩, ⟨26, true, (94911/1000000)⟩, ⟨267, true, (138669/1000000)⟩, ⟨567, true, (161763/1000000)⟩, ⟨789, true, (74503/500000)⟩, ⟨78, false, (40127/125000)⟩, ⟨569, true, (52341/250000)⟩, ⟨14, true, (440971/1000000)⟩, ⟨369, false, (237351/500000)⟩, ⟨13, true, (213037/500000)⟩, ⟨359, true, (304681/1000000)⟩, ⟨78, true, (108123/500000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨89, false, (107453/125000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨35, false, (174137/200000)⟩, ⟨34, false, (157896308451/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (377803479861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 17, 18, 31, 32, 33, 34, 39, 59, 60, 61, 64, 65, 66, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 77, [9, 37, 32], ⟨29, true, (280911/1000000)⟩⟩, ⟨.polynomial 49, [24, 8, 29], ⟨37, false, (17003/50000)⟩⟩, ⟨.polynomial 49, [25, 4, 30], ⟨79, false, (22537/50000)⟩⟩, ⟨.polynomial 78, [42, 40, 17], ⟨59, true, (98841/250000)⟩⟩, ⟨.polynomial 51, [42, 12, 31], ⟨17, true, (75041/250000)⟩⟩, ⟨.polynomial 79, [24, 12, 17], ⟨89, true, (11562/15625)⟩⟩, ⟨.polynomial 53, [39, 16, 33], ⟨127, true, (324669/1000000)⟩⟩, ⟨.polynomial 54, [36, 35, 13], ⟨139, true, (92533/250000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (92533/250000)⟩, ⟨127, true, (324669/1000000)⟩, ⟨89, true, (11562/15625)⟩, ⟨17, true, (75041/250000)⟩, ⟨59, true, (98841/250000)⟩, ⟨79, false, (22537/50000)⟩, ⟨37, false, (17003/50000)⟩, ⟨29, true, (280911/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [19, 11, 34], ⟨568, true, (442201/1000000)⟩⟩, ⟨.polynomial 58, [13, 46, 8, 17, 6], ⟨26, true, (100197/1000000)⟩⟩, ⟨.polynomial 80, [12, 47, 10, 18, 7], ⟨36, true, (48433/200000)⟩⟩, ⟨.polynomial 59, [19, 5, 48, 30, 8], ⟨68, true, (232037/1000000)⟩⟩, ⟨.polynomial 6, [53, 42, 12, 43, 37], ⟨389, true, (149273/1000000)⟩⟩, ⟨.polynomial 81, [30, 18, 54, 42, 11], ⟨138, true, (16091/100000)⟩⟩, ⟨.polynomial 64, [33, 42, 21, 19, 12], ⟨789, true, (84751/500000)⟩⟩, ⟨.polynomial 82, [23, 0, 22, 41, 28], ⟨679, true, (168837/1000000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (168837/1000000)⟩, ⟨789, true, (84751/500000)⟩, ⟨138, true, (16091/100000)⟩, ⟨389, true, (149273/1000000)⟩, ⟨68, true, (232037/1000000)⟩, ⟨36, true, (48433/200000)⟩, ⟨26, true, (100197/1000000)⟩, ⟨568, true, (442201/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 65, [34, 20, 12, 17, 16, 50, 40], ⟨279, true, (106901/500000)⟩⟩, ⟨.polynomial 21, [32, 45, 12, 47, 57, 9, 40], ⟨147, true, (58443/250000)⟩⟩, ⟨.polynomial 22, [26, 5, 44, 18, 6, 46, 34], ⟨78, true, (113267/500000)⟩⟩, ⟨.polynomial 67, [30, 6, 45, 37, 10, 47, 35], ⟨578, true, (19719/100000)⟩⟩, ⟨.polynomial 68, [61, 4, 7, 28, 20, 46, 42], ⟨367, true, (15679/125000)⟩⟩, ⟨.polynomial 83, [60, 6, 58, 1, 17, 47, 34], ⟨569, true, (220771/1000000)⟩⟩, ⟨.polynomial 69, [12, 59, 54], ⟨29, true, (286197/1000000)⟩⟩, ⟨.polynomial 30, [65, 46, 19], ⟨359, true, (327101/1000000)⟩⟩]
def state20 : List Endpoint := [⟨359, true, (327101/1000000)⟩, ⟨29, true, (286197/1000000)⟩, ⟨569, true, (220771/1000000)⟩, ⟨367, true, (15679/125000)⟩, ⟨578, true, (19719/100000)⟩, ⟨78, true, (113267/500000)⟩, ⟨147, true, (58443/250000)⟩, ⟨279, true, (106901/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨359, true, (327101/1000000)⟩, ⟨29, true, (286197/1000000)⟩, ⟨569, true, (220771/1000000)⟩, ⟨367, true, (15679/125000)⟩, ⟨78, true, (113267/500000)⟩, ⟨147, true, (58443/250000)⟩, ⟨279, true, (106901/500000)⟩, ⟨679, true, (168837/1000000)⟩, ⟨789, true, (84751/500000)⟩, ⟨138, true, (16091/100000)⟩, ⟨36, true, (48433/200000)⟩, ⟨127, true, (324669/1000000)⟩, ⟨79, false, (22537/50000)⟩, ⟨39, true, (370513/500000)⟩, ⟨237, true, (188041/1000000)⟩, ⟨37, true, (66009/250000)⟩, ⟨27, true, (70393/500000)⟩, ⟨67, true, (28541/250000)⟩, ⟨124, false, (859431/1000000)⟩, ⟨235, false, (165609/250000)⟩, ⟨89, false, (107453/125000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨678, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (2023748151/15625000000)⟩, ⟨35, true, (184878252057/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 17, 21, 24, 25, 26, 28, 32, 44, 45, 46, 47, 50, 52, 55, 56, 58, 59, 60, 61, 63, 65, 66, 67] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [30, 29, 2], ⟨59, true, (406771/1000000)⟩⟩, ⟨.polynomial 35, [18, 30, 8], ⟨79, true, (376001/1000000)⟩⟩, ⟨.polynomial 71, [6, 0, 22], ⟨789, false, (257089/1000000)⟩⟩, ⟨.polynomial 72, [17, 9, 26], ⟨239, true, (494843/1000000)⟩⟩, ⟨.polynomial 41, [7, 27, 11], ⟨369, true, (387269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [26, 0, 34, 15, 4, 5], ⟨569, true, (58169/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [27, 29, 4, 21, 27], ⟨37, false, (13551/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [28, 30, 5, 22, 38, 27], ⟨78, false, (300231/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, false, (300231/1000000)⟩, ⟨37, false, (13551/40000)⟩, ⟨569, true, (58169/250000)⟩, ⟨369, true, (387269/1000000)⟩, ⟨239, true, (494843/1000000)⟩, ⟨789, false, (257089/1000000)⟩, ⟨79, true, (376001/1000000)⟩, ⟨59, true, (406771/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [29, 31, 6, 23, 40, 8], ⟨357, true, (192059/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [21, 16, 38, 26, 25, 10], ⟨26, true, (3173/31250)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [22, 17, 39, 27, 3, 33], ⟨367, false, (39879/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [23, 18, 40, 28, 31, 8], ⟨689, false, (258789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [32, 20, 10, 16, 45, 40, 8], ⟨237, true, (12431/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [32, 4, 39, 0, 3, 23, 43], ⟨67, true, (1819/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [33, 5, 40, 1, 15, 27, 13], ⟨79, true, (386253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [34, 6, 41, 2, 40, 10, 9], ⟨679, true, (141/800)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (141/800)⟩, ⟨79, true, (386253/1000000)⟩, ⟨67, true, (1819/15625)⟩, ⟨237, true, (12431/62500)⟩, ⟨689, false, (258789/500000)⟩, ⟨367, false, (39879/250000)⟩, ⟨26, true, (3173/31250)⟩, ⟨357, true, (192059/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [34, 21, 27, 43, 44, 40, 25], ⟨378, true, (25087/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [5, 25, 1, 39, 27, 48, 30], ⟨37, true, (276287/1000000)⟩⟩, ⟨.polynomial 49, [0, 3, 41], ⟨39, true, (37777/50000)⟩⟩, ⟨.polynomial 49, [40, 4, 42], ⟨37, false, (328523/1000000)⟩⟩, ⟨.polynomial 49, [41, 2, 43], ⟨79, false, (438489/1000000)⟩⟩, ⟨.polynomial 84, [0, 7, 50], ⟨679, false, (229073/1000000)⟩⟩, ⟨.polynomial 85, [44, 6, 30], ⟨689, true, (13711/31250)⟩⟩, ⟨.polynomial 80, [5, 52, 4, 9, 2], ⟨36, true, (259189/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (259189/1000000)⟩, ⟨689, true, (13711/31250)⟩, ⟨679, false, (229073/1000000)⟩, ⟨79, false, (438489/1000000)⟩, ⟨37, false, (328523/1000000)⟩, ⟨39, true, (37777/50000)⟩, ⟨37, true, (276287/1000000)⟩, ⟨378, true, (25087/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨36, true, (259189/1000000)⟩, ⟨689, true, (13711/31250)⟩, ⟨679, false, (229073/1000000)⟩, ⟨37, false, (328523/1000000)⟩, ⟨39, true, (37777/50000)⟩, ⟨37, true, (276287/1000000)⟩, ⟨378, true, (25087/250000)⟩, ⟨79, true, (386253/1000000)⟩, ⟨67, true, (1819/15625)⟩, ⟨689, false, (258789/500000)⟩, ⟨367, false, (39879/250000)⟩, ⟨78, false, (300231/1000000)⟩, ⟨367, true, (15679/125000)⟩, ⟨89, false, (107453/125000)⟩, ⟨39, false, (3155371933/3906250000)⟩, ⟨678, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨38, true, (2023748151/15625000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 16, 27, 44, 45, 46, 47, 53, 55] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 86, [0, 6, 18, 12, 3], ⟨368, true, (128621/1000000)⟩⟩, ⟨.polynomial 87, [9, 2, 18, 16, 3], ⟨68, true, (65183/250000)⟩⟩, ⟨.polynomial 63, [7, 17, 10, 8, 12], ⟨78, true, (234313/1000000)⟩⟩, ⟨.polynomial 64, [0, 19, 10, 9, 6], ⟨789, true, (23039/125000)⟩⟩, ⟨.polynomial 82, [12, 0, 11, 19, 6], ⟨78, true, (3131/12500)⟩⟩, ⟨.polynomial 82, [13, 1, 12, 20, 16], ⟨679, true, (95557/500000)⟩⟩, ⟨.polynomial 28, [22, 4, 13, 5, 10, 21, 15], ⟨37, true, (4353/15625)⟩⟩, ⟨.polynomial 35, [15, 24, 1], ⟨79, true, (40053/100000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (40053/100000)⟩, ⟨37, true, (4353/15625)⟩, ⟨679, true, (95557/500000)⟩, ⟨78, true, (3131/12500)⟩, ⟨789, true, (23039/125000)⟩, ⟨78, true, (234313/1000000)⟩, ⟨68, true, (65183/250000)⟩, ⟨368, true, (128621/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [3, 21, 4], ⟨79, false, (6638/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [23, 25, 1, 2, 27, 22], ⟨78, false, (54039/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 7,8, false⟩, [1, 4, 27, 18, 0, 6], ⟨678, false, (86499/1000000)⟩⟩]
def state25 : List Endpoint := [⟨678, false, (86499/1000000)⟩, ⟨78, false, (54039/200000)⟩, ⟨79, false, (6638/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 26) (u := 0) (low := (93/1000)) (high := (86499/1000000))
    hstate25 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppmmmp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmpm
