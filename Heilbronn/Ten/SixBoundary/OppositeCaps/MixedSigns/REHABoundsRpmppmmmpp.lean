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

/-! The scalar contradiction of the HA/RE route BoundsRpmppmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmpp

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

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (2071288247/2520040000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 45, 41], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [69, 59, 66, 65, 16], ⟨25, true, (209631/1000000)⟩⟩, ⟨.polynomial 2, [66, 32, 64, 35, 3], ⟨37, true, (99877/1000000)⟩⟩, ⟨.polynomial 3, [49, 34, 45, 40, 12], ⟨146, true, (3201/20000)⟩⟩, ⟨.polynomial 4, [48, 35, 46, 38, 13], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 5, [55, 29, 45, 39, 10], ⟨139, true, (104941/500000)⟩⟩, ⟨.polynomial 6, [52, 30, 46, 35, 11], ⟨149, true, (23921/200000)⟩⟩, ⟨.polynomial 7, [67, 48, 63, 52, 6], ⟨27, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨27, true, (102863/1000000)⟩, ⟨149, true, (23921/200000)⟩, ⟨139, true, (104941/500000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (3201/20000)⟩, ⟨37, true, (99877/1000000)⟩, ⟨25, true, (209631/1000000)⟩, ⟨147, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 67, 39, 6, 50, 72, 22], ⟨236, true, (14349/100000)⟩⟩, ⟨.polynomial 9, [40, 67, 31, 73, 3, 68, 23], ⟨369, true, (5741/40000)⟩⟩, ⟨.polynomial 10, [61, 67, 44, 76, 60, 69, 15], ⟨36, true, (61103/500000)⟩⟩, ⟨.polynomial 11, [58, 68, 40, 77, 57, 70, 16], ⟨46, true, (123199/1000000)⟩⟩, ⟨.polynomial 12, [59, 68, 41, 4, 56, 72, 19], ⟨57, true, (140771/1000000)⟩⟩, ⟨.polynomial 13, [60, 68, 42, 78, 59, 71, 18], ⟨49, true, (306903/1000000)⟩⟩, ⟨.polynomial 14, [74, 46, 66, 52, 0, 47, 31], ⟨479, true, (2537/25000)⟩⟩, ⟨.polynomial 15, [74, 9, 69, 49, 73, 46, 31], ⟨569, true, (5741/40000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (5741/40000)⟩, ⟨479, true, (2537/25000)⟩, ⟨49, true, (306903/1000000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨36, true, (61103/500000)⟩, ⟨369, true, (5741/40000)⟩, ⟨236, true, (14349/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 46, 9, 65, 56, 52, 22], ⟨137, true, (11593/100000)⟩⟩, ⟨.polynomial 17, [64, 39, 46, 56, 63, 1, 22], ⟨469, true, (165561/1000000)⟩⟩, ⟨.polynomial 18, [10, 78, 63], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 19, [8, 73, 9], ⟨39, true, (358731/1000000)⟩⟩, ⟨.polynomial 20, [8, 77, 16], ⟨14, true, (376249/1000000)⟩⟩, ⟨.polynomial 21, [9, 75, 3], ⟨49, true, (1193/3125)⟩⟩, ⟨.polynomial 22, [81, 76, 6], ⟨59, true, (13181/40000)⟩⟩, ⟨.polynomial 23, [14, 65, 54], ⟨123, true, (32949/100000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (32949/100000)⟩, ⟨59, true, (13181/40000)⟩, ⟨49, true, (1193/3125)⟩, ⟨14, true, (376249/1000000)⟩, ⟨39, true, (358731/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨469, true, (165561/1000000)⟩, ⟨137, true, (11593/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 54, 9], ⟨349, true, (7187/25000)⟩⟩, ⟨.polynomial 25, [71, 28], ⟨249, true, (362483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [46, 71, 86, 18, 5, 72], ⟨147, true, (15003/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [47, 72, 87, 19, 5, 1], ⟨479, true, (104329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [48, 73, 88, 20, 83, 68, 21], ⟨179, true, (123199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [48, 68, 83, 95, 93, 80, 61], ⟨356, true, (32703/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [49, 69, 84, 96, 91, 77, 56], ⟨456, true, (144211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [49, 67, 91, 28, 90, 1, 0], ⟨567, true, (7847/62500)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (7847/62500)⟩, ⟨456, true, (144211/1000000)⟩, ⟨356, true, (32703/100000)⟩, ⟨179, true, (123199/1000000)⟩, ⟨479, true, (104329/1000000)⟩, ⟨147, true, (15003/100000)⟩, ⟨249, true, (362483/1000000)⟩, ⟨349, true, (7187/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [50, 68, 92, 29, 9, 64, 58], ⟨579, true, (35147/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [49, 64, 90, 22, 11, 8, 26], ⟨469, true, (180201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [50, 65, 91, 23, 11, 66, 58], ⟨569, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 66, 92, 24, 87, 65, 6], ⟨679, true, (124801/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [50, 31, 93, 95, 104, 87, 12], ⟨236, true, (152533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 32, 94, 96, 18, 84, 83], ⟨246, true, (339337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 33, 95, 97, 98, 66, 11], ⟨467, true, (25259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 62, 92, 26, 107, 90, 87], ⟨237, true, (22547/200000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (22547/200000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339337/1000000)⟩, ⟨236, true, (152533/1000000)⟩, ⟨679, true, (124801/1000000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩, ⟨579, true, (35147/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (22547/200000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339337/1000000)⟩, ⟨236, true, (152533/1000000)⟩, ⟨679, true, (124801/1000000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩, ⟨579, true, (35147/250000)⟩, ⟨567, true, (7847/62500)⟩, ⟨356, true, (32703/100000)⟩, ⟨479, true, (104329/1000000)⟩, ⟨59, true, (13181/40000)⟩, ⟨39, true, (358731/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨137, true, (11593/100000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨139, true, (104941/500000)⟩, ⟨146, true, (3201/20000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 17, 20, 21, 23, 28, 34, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 91, 94, 95, 97, 99, 100, 103, 104, 105, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [29, 5, 63, 66, 69, 12], ⟨36, true, (25037/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [30, 6, 64, 67, 34, 20], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [29, 50, 59, 2, 57, 18, 42], ⟨179, true, (16301/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [29, 50, 59, 6, 63, 56, 48], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [29, 48, 61, 62, 75, 19, 70], ⟨67, true, (9707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [29, 22, 61, 7, 27, 48, 23], ⟨568, false, (727081/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [27, 44, 60, 62, 6, 20, 52], ⟨367, true, (101119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [27, 17, 53, 58, 80, 20, 77], ⟨27, true, (135977/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (135977/1000000)⟩, ⟨367, true, (101119/1000000)⟩, ⟨568, false, (727081/1000000)⟩, ⟨67, true, (9707/100000)⟩, ⟨456, true, (18177/125000)⟩, ⟨179, true, (16301/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨36, true, (25037/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 18, 54, 59, 55, 25, 46], ⟨167, true, (50273/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 17, 2, 57, 59, 52, 50], ⟨478, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [4, 47, 49, 18, 79, 9, 78], ⟨37, true, (15297/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [5, 48, 50, 19, 73, 14, 72], ⟨237, true, (24881/200000)⟩⟩, ⟨.polynomial 26, [23, 47], ⟨259, true, (60763/250000)⟩⟩, ⟨.polynomial 27, [72, 34], ⟨249, true, (431201/1000000)⟩⟩, ⟨.polynomial 28, [15, 5], ⟨124, true, (44277/62500)⟩⟩, ⟨.polynomial 29, [7, 82, 73], ⟨24, true, (321977/1000000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (321977/1000000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (431201/1000000)⟩, ⟨259, true, (60763/250000)⟩, ⟨237, true, (24881/200000)⟩, ⟨37, true, (15297/100000)⟩, ⟨478, true, (29129/250000)⟩, ⟨167, true, (50273/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [31, 79, 22], ⟨49, true, (991/2500)⟩⟩, ⟨.polynomial 31, [83, 80, 22], ⟨59, true, (169269/500000)⟩⟩, ⟨.polynomial 32, [13, 81, 22], ⟨79, true, (314871/1000000)⟩⟩, ⟨.polynomial 33, [7, 76, 67], ⟨235, true, (62081/200000)⟩⟩, ⟨.polynomial 34, [23, 76, 67], ⟨123, true, (338533/1000000)⟩⟩, ⟨.polynomial 35, [69, 67, 28], ⟨359, true, (81647/250000)⟩⟩, ⟨.polynomial 36, [23, 12, 59], ⟨468, true, (38819/125000)⟩⟩, ⟨.polynomial 1, [96, 5, 93, 92, 54], ⟨25, true, (27039/125000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (27039/125000)⟩, ⟨468, true, (38819/125000)⟩, ⟨359, true, (81647/250000)⟩, ⟨123, true, (338533/1000000)⟩, ⟨235, true, (62081/200000)⟩, ⟨79, true, (314871/1000000)⟩, ⟨59, true, (169269/500000)⟩, ⟨49, true, (991/2500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 3, [9, 71, 80, 76, 50], ⟨146, true, (162083/1000000)⟩⟩, ⟨.polynomial 5, [4, 65, 80, 74, 48], ⟨139, true, (216571/1000000)⟩⟩, ⟨.polynomial 6, [11, 66, 81, 71, 49], ⟨149, true, (60613/500000)⟩⟩, ⟨.polynomial 8, [6, 93, 74, 3, 83, 96, 57], ⟨236, true, (7641/50000)⟩⟩, ⟨.polynomial 11, [88, 93, 73, 99, 13, 94, 51], ⟨46, true, (6241/50000)⟩⟩, ⟨.polynomial 37, [78, 92, 76, 11, 38, 93, 60], ⟨156, true, (134131/1000000)⟩⟩, ⟨.polynomial 38, [99, 86, 39, 102, 96, 9, 53], ⟨36, true, (134291/1000000)⟩⟩, ⟨.polynomial 14, [98, 9, 12, 84, 14, 79, 64], ⟨479, true, (3027/25000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (3027/25000)⟩, ⟨36, true, (134291/1000000)⟩, ⟨156, true, (134131/1000000)⟩, ⟨46, true, (6241/50000)⟩, ⟨236, true, (7641/50000)⟩, ⟨149, true, (60613/500000)⟩, ⟨139, true, (216571/1000000)⟩, ⟨146, true, (162083/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (3027/25000)⟩, ⟨36, true, (134291/1000000)⟩, ⟨156, true, (134131/1000000)⟩, ⟨46, true, (6241/50000)⟩, ⟨236, true, (7641/50000)⟩, ⟨149, true, (60613/500000)⟩, ⟨139, true, (216571/1000000)⟩, ⟨146, true, (162083/1000000)⟩, ⟨468, true, (38819/125000)⟩, ⟨359, true, (81647/250000)⟩, ⟨235, true, (62081/200000)⟩, ⟨79, true, (314871/1000000)⟩, ⟨59, true, (169269/500000)⟩, ⟨24, true, (321977/1000000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (431201/1000000)⟩, ⟨259, true, (60763/250000)⟩, ⟨237, true, (24881/200000)⟩, ⟨37, true, (15297/100000)⟩, ⟨27, true, (135977/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨179, true, (16301/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 28, 29, 30, 50, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [65, 6, 62, 50, 12, 48, 34], ⟨569, true, (152857/1000000)⟩⟩, ⟨.polynomial 20, [4, 65, 8], ⟨14, true, (379903/1000000)⟩⟩, ⟨.polynomial 22, [67, 64, 1], ⟨59, true, (338857/1000000)⟩⟩, ⟨.polynomial 23, [7, 60, 51], ⟨123, true, (16941/50000)⟩⟩, ⟨.polynomial 24, [56, 51, 4], ⟨349, true, (7677/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [43, 64, 71, 24, 3, 19], ⟨147, true, (30513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [44, 65, 72, 25, 3, 22, 49], ⟨579, true, (148499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [44, 62, 69, 77, 75, 17, 16], ⟨356, true, (177759/500000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (177759/500000)⟩, ⟨579, true, (148499/1000000)⟩, ⟨147, true, (30513/200000)⟩, ⟨349, true, (7677/25000)⟩, ⟨123, true, (16941/50000)⟩, ⟨59, true, (338857/1000000)⟩, ⟨14, true, (379903/1000000)⟩, ⟨569, true, (152857/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [45, 63, 70, 78, 26, 25, 55], ⟨367, true, (27627/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [45, 61, 75, 27, 74, 1, 29], ⟨567, true, (132277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [44, 58, 74, 11, 7, 19, 52], ⟨569, true, (160559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [45, 59, 75, 12, 22, 58, 32], ⟨679, true, (211/1600)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [44, 14, 76, 77, 84, 22, 8], ⟨236, true, (158273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [45, 15, 77, 78, 26, 73, 27], ⟨246, true, (174123/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [46, 16, 78, 79, 80, 59, 8], ⟨467, true, (101393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [45, 64, 73, 32, 85, 16, 80], ⟨67, true, (98099/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (98099/1000000)⟩, ⟨467, true, (101393/1000000)⟩, ⟨246, true, (174123/500000)⟩, ⟨236, true, (158273/1000000)⟩, ⟨679, true, (211/1600)⟩, ⟨569, true, (160559/1000000)⟩, ⟨567, true, (132277/1000000)⟩, ⟨367, true, (27627/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [46, 65, 74, 33, 72, 22, 58], ⟨179, true, (65617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 65, 74, 4, 32, 12, 22], ⟨469, true, (191093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [46, 25, 75, 4, 44, 62, 41], ⟨568, false, (181759/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [43, 19, 66, 71, 91, 32, 88], ⟨27, true, (139703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 20, 67, 72, 68, 27, 60], ⟨167, true, (4031/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 11, 12, 70, 72, 65, 29], ⟨478, true, (24101/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 61, 63, 12, 90, 23, 89], ⟨37, true, (154139/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 62, 64, 13, 33, 10, 84], ⟨237, true, (129159/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (129159/1000000)⟩, ⟨37, true, (154139/1000000)⟩, ⟨478, true, (24101/200000)⟩, ⟨167, true, (4031/40000)⟩, ⟨27, true, (139703/1000000)⟩, ⟨568, false, (181759/250000)⟩, ⟨469, true, (191093/1000000)⟩, ⟨179, true, (65617/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [21, 61], ⟨259, true, (49987/200000)⟩⟩, ⟨.polynomial 27, [39, 50], ⟨249, true, (55021/125000)⟩⟩, ⟨.polynomial 28, [11, 5], ⟨124, true, (354509/500000)⟩⟩, ⟨.polynomial 29, [7, 93, 86], ⟨24, true, (325703/1000000)⟩⟩, ⟨.polynomial 30, [31, 90, 10], ⟨49, true, (408913/1000000)⟩⟩, ⟨.polynomial 31, [94, 91, 18], ⟨59, true, (346559/1000000)⟩⟩, ⟨.polynomial 32, [14, 92, 18], ⟨79, true, (161487/500000)⟩⟩, ⟨.polynomial 33, [7, 89, 80], ⟨235, true, (315159/1000000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (315159/1000000)⟩, ⟨79, true, (161487/500000)⟩, ⟨59, true, (346559/1000000)⟩, ⟨49, true, (408913/1000000)⟩, ⟨24, true, (325703/1000000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (55021/125000)⟩, ⟨259, true, (49987/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨235, true, (315159/1000000)⟩, ⟨79, true, (161487/500000)⟩, ⟨59, true, (346559/1000000)⟩, ⟨49, true, (408913/1000000)⟩, ⟨24, true, (325703/1000000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (55021/125000)⟩, ⟨259, true, (49987/200000)⟩, ⟨237, true, (129159/1000000)⟩, ⟨37, true, (154139/1000000)⟩, ⟨478, true, (24101/200000)⟩, ⟨27, true, (139703/1000000)⟩, ⟨179, true, (65617/500000)⟩, ⟨467, true, (101393/1000000)⟩, ⟨236, true, (158273/1000000)⟩, ⟨356, true, (177759/500000)⟩, ⟨579, true, (148499/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 19, 24, 25, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [14, 53, 44], ⟨123, true, (344273/1000000)⟩⟩, ⟨.polynomial 35, [46, 44, 17], ⟨359, true, (334499/1000000)⟩⟩, ⟨.polynomial 36, [15, 12, 37], ⟨468, true, (157449/500000)⟩⟩, ⟨.polynomial 3, [8, 47, 56, 52, 28], ⟨146, true, (81083/500000)⟩⟩, ⟨.polynomial 5, [3, 42, 56, 50, 27], ⟨139, true, (3394/15625)⟩⟩, ⟨.polynomial 6, [10, 43, 57, 47, 28], ⟨149, true, (30323/250000)⟩⟩, ⟨.polynomial 11, [62, 66, 48, 72, 11, 67, 29], ⟨46, true, (62443/500000)⟩⟩, ⟨.polynomial 37, [53, 65, 51, 9, 22, 66, 36], ⟨156, true, (34557/250000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (34557/250000)⟩, ⟨46, true, (62443/500000)⟩, ⟨149, true, (30323/250000)⟩, ⟨139, true, (3394/15625)⟩, ⟨146, true, (81083/500000)⟩, ⟨468, true, (157449/500000)⟩, ⟨359, true, (334499/1000000)⟩, ⟨123, true, (344273/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [72, 61, 23, 75, 69, 7, 31], ⟨36, true, (138137/1000000)⟩⟩, ⟨.polynomial 14, [71, 7, 10, 59, 12, 54, 40], ⟨479, true, (124389/1000000)⟩⟩, ⟨.polynomial 20, [3, 70, 6], ⟨14, true, (95013/250000)⟩⟩, ⟨.polynomial 24, [59, 54, 1], ⟨349, true, (310389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [46, 67, 74, 23, 1, 17], ⟨147, true, (38167/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [47, 68, 75, 24, 15, 20, 52], ⟨579, true, (9409/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 65, 72, 80, 78, 14, 12], ⟨356, true, (179983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [48, 66, 73, 81, 24, 23, 58], ⟨367, true, (111643/1000000)⟩⟩]
def state14 : List Endpoint := [⟨367, true, (111643/1000000)⟩, ⟨356, true, (179983/500000)⟩, ⟨579, true, (9409/62500)⟩, ⟨147, true, (38167/250000)⟩, ⟨349, true, (310389/1000000)⟩, ⟨14, true, (95013/250000)⟩, ⟨479, true, (124389/1000000)⟩, ⟨36, true, (138137/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [48, 64, 78, 25, 77, 1, 33], ⟨567, true, (33213/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 61, 77, 8, 19, 15, 55], ⟨569, true, (162759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 62, 78, 9, 19, 61, 30], ⟨679, true, (4169/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 11, 79, 80, 87, 19, 18], ⟨236, true, (159711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [48, 12, 80, 81, 24, 76, 25], ⟨246, true, (559/1600)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [49, 13, 81, 82, 83, 62, 8], ⟨467, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 67, 76, 30, 88, 13, 83], ⟨67, true, (49287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [49, 68, 77, 31, 75, 18, 61], ⟨179, true, (65657/500000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (65657/500000)⟩, ⟨67, true, (49287/500000)⟩, ⟨467, true, (101407/1000000)⟩, ⟨246, true, (559/1600)⟩, ⟨236, true, (159711/1000000)⟩, ⟨679, true, (4169/31250)⟩, ⟨569, true, (162759/1000000)⟩, ⟨567, true, (33213/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 68, 77, 4, 30, 12, 18], ⟨469, true, (192871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [49, 21, 78, 4, 47, 65, 44], ⟨568, false, (72703/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [46, 16, 69, 74, 94, 30, 91], ⟨27, true, (140123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 17, 70, 75, 71, 23, 63], ⟨167, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 11, 12, 73, 75, 68, 25], ⟨478, true, (60527/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 64, 66, 12, 93, 20, 92], ⟨37, true, (154631/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 65, 67, 13, 30, 10, 87], ⟨237, true, (129951/1000000)⟩⟩, ⟨.polynomial 26, [33, 64], ⟨259, true, (3994/15625)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (3994/15625)⟩, ⟨237, true, (129951/1000000)⟩, ⟨37, true, (154631/1000000)⟩, ⟨478, true, (60527/500000)⟩, ⟨167, true, (6299/62500)⟩, ⟨27, true, (140123/1000000)⟩, ⟨568, false, (72703/100000)⟩, ⟨469, true, (192871/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, true, (3994/15625)⟩, ⟨237, true, (129951/1000000)⟩, ⟨37, true, (154631/1000000)⟩, ⟨478, true, (60527/500000)⟩, ⟨167, true, (6299/62500)⟩, ⟨27, true, (140123/1000000)⟩, ⟨568, false, (72703/100000)⟩, ⟨469, true, (192871/1000000)⟩, ⟨179, true, (65657/500000)⟩, ⟨67, true, (49287/500000)⟩, ⟨467, true, (101407/1000000)⟩, ⟨236, true, (159711/1000000)⟩, ⟨679, true, (4169/31250)⟩, ⟨569, true, (162759/1000000)⟩, ⟨356, true, (179983/500000)⟩, ⟨579, true, (9409/62500)⟩, ⟨46, true, (62443/500000)⟩, ⟨124, true, (354509/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 25, 37, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [17, 22], ⟨249, true, (110133/250000)⟩⟩, ⟨.polynomial 28, [11, 5], ⟨124, true, (709041/1000000)⟩⟩, ⟨.polynomial 29, [7, 64, 57], ⟨24, true, (326123/1000000)⟩⟩, ⟨.polynomial 30, [19, 61, 10], ⟨49, true, (410757/1000000)⟩⟩, ⟨.polynomial 31, [65, 62, 17], ⟨59, true, (348759/1000000)⟩⟩, ⟨.polynomial 32, [14, 63, 17], ⟨79, true, (162491/500000)⟩⟩, ⟨.polynomial 33, [7, 60, 51], ⟨235, true, (315951/1000000)⟩⟩, ⟨.polynomial 34, [18, 60, 51], ⟨123, true, (345711/1000000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (345711/1000000)⟩, ⟨235, true, (315951/1000000)⟩, ⟨79, true, (162491/500000)⟩, ⟨59, true, (348759/1000000)⟩, ⟨49, true, (410757/1000000)⟩, ⟨24, true, (326123/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨249, true, (110133/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [53, 51, 23], ⟨359, true, (10517/31250)⟩⟩, ⟨.polynomial 36, [19, 12, 45], ⟨468, true, (315461/1000000)⟩⟩, ⟨.polynomial 3, [8, 54, 63, 59, 36], ⟨146, true, (162169/1000000)⟩⟩, ⟨.polynomial 5, [3, 49, 63, 57, 35], ⟨139, true, (108689/500000)⟩⟩, ⟨.polynomial 6, [10, 50, 64, 54, 36], ⟨149, true, (24259/200000)⟩⟩, ⟨.polynomial 11, [69, 73, 55, 79, 11, 74, 37], ⟨46, true, (124889/1000000)⟩⟩, ⟨.polynomial 37, [60, 72, 58, 9, 28, 73, 44], ⟨156, true, (69487/500000)⟩⟩, ⟨.polynomial 38, [79, 68, 29, 82, 76, 7, 39], ⟨36, true, (138799/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (138799/1000000)⟩, ⟨156, true, (69487/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨139, true, (108689/500000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨468, true, (315461/1000000)⟩, ⟨359, true, (10517/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [78, 7, 10, 66, 12, 61, 48], ⟨479, true, (31271/250000)⟩⟩, ⟨.polynomial 20, [3, 77, 6], ⟨14, true, (190029/500000)⟩⟩, ⟨.polynomial 24, [66, 61, 1], ⟨349, true, (77771/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [54, 74, 81, 24, 1, 17], ⟨147, true, (4771/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [55, 75, 82, 25, 15, 20, 59], ⟨579, true, (4739/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 72, 79, 87, 85, 14, 12], ⟨356, true, (360847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 73, 80, 88, 24, 23, 65], ⟨367, true, (111889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [56, 71, 85, 25, 84, 1, 41], ⟨567, true, (66491/500000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (66491/500000)⟩, ⟨367, true, (111889/1000000)⟩, ⟨356, true, (360847/1000000)⟩, ⟨579, true, (4739/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨349, true, (77771/250000)⟩, ⟨14, true, (190029/500000)⟩, ⟨479, true, (31271/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [55, 68, 84, 8, 19, 15, 62], ⟨569, true, (163357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 69, 85, 9, 19, 68, 33], ⟨679, true, (66873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 11, 86, 87, 94, 19, 18], ⟨236, true, (80013/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [56, 12, 87, 88, 89, 68, 7], ⟨467, true, (3169/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [55, 73, 82, 29, 94, 12, 89], ⟨67, true, (3083/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 74, 83, 30, 81, 17, 67], ⟨179, true, (65667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 74, 83, 3, 29, 11, 17], ⟨469, true, (96511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [52, 14, 74, 79, 99, 28, 96], ⟨27, true, (14017/100000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (14017/100000)⟩, ⟨469, true, (96511/500000)⟩, ⟨179, true, (65667/500000)⟩, ⟨67, true, (3083/31250)⟩, ⟨467, true, (3169/31250)⟩, ⟨236, true, (80013/500000)⟩, ⟨679, true, (66873/500000)⟩, ⟨569, true, (163357/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 8, 9, 77, 79, 72, 22], ⟨478, true, (969/8000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [39, 69, 70, 9, 97, 17, 96], ⟨37, true, (38679/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [40, 70, 71, 10, 27, 7, 91], ⟨237, true, (130093/1000000)⟩⟩, ⟨.polynomial 26, [30, 69], ⟨259, true, (128619/500000)⟩⟩, ⟨.polynomial 27, [34, 58], ⟨249, true, (220273/500000)⟩⟩, ⟨.polynomial 28, [9, 41], ⟨124, true, (354521/500000)⟩⟩, ⟨.polynomial 29, [6, 100, 93], ⟨24, true, (32617/100000)⟩⟩, ⟨.polynomial 30, [25, 97, 8], ⟨49, true, (410911/1000000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (410911/1000000)⟩, ⟨24, true, (32617/100000)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (220273/500000)⟩, ⟨259, true, (128619/500000)⟩, ⟨237, true, (130093/1000000)⟩, ⟨37, true, (38679/250000)⟩, ⟨478, true, (969/8000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨49, true, (410911/1000000)⟩, ⟨24, true, (32617/100000)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (220273/500000)⟩, ⟨259, true, (128619/500000)⟩, ⟨237, true, (130093/1000000)⟩, ⟨37, true, (38679/250000)⟩, ⟨478, true, (969/8000)⟩, ⟨27, true, (14017/100000)⟩, ⟨179, true, (65667/500000)⟩, ⟨67, true, (3083/31250)⟩, ⟨467, true, (3169/31250)⟩, ⟨236, true, (80013/500000)⟩, ⟨679, true, (66873/500000)⟩, ⟨569, true, (163357/1000000)⟩, ⟨356, true, (360847/1000000)⟩, ⟨579, true, (4739/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨167, true, (6299/62500)⟩, ⟨568, false, (72703/100000)⟩, ⟨456, true, (18177/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (122657589/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 26, 27, 29, 44, 46, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [64, 61, 14], ⟨59, true, (349357/1000000)⟩⟩, ⟨.polynomial 32, [11, 62, 14], ⟨79, true, (162701/500000)⟩⟩, ⟨.polynomial 33, [7, 59, 50], ⟨235, true, (316093/1000000)⟩⟩, ⟨.polynomial 34, [15, 59, 50], ⟨123, true, (173013/500000)⟩⟩, ⟨.polynomial 35, [52, 50, 20], ⟨359, true, (21103/62500)⟩⟩, ⟨.polynomial 36, [16, 12, 46], ⟨468, true, (315533/1000000)⟩⟩, ⟨.polynomial 5, [2, 49, 61, 55, 35], ⟨139, true, (217413/1000000)⟩⟩, ⟨.polynomial 37, [56, 68, 54, 6, 22, 69, 42], ⟨156, true, (6957/50000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (6957/50000)⟩, ⟨139, true, (217413/1000000)⟩, ⟨468, true, (315533/1000000)⟩, ⟨359, true, (21103/62500)⟩, ⟨123, true, (173013/500000)⟩, ⟨235, true, (316093/1000000)⟩, ⟨79, true, (162701/500000)⟩, ⟨59, true, (349357/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 38, [75, 64, 23, 78, 72, 4, 37], ⟨36, true, (138933/1000000)⟩⟩, ⟨.polynomial 14, [74, 4, 7, 62, 9, 57, 46], ⟨479, true, (125277/1000000)⟩⟩, ⟨.polynomial 24, [61, 56, 0], ⟨349, true, (311277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [51, 69, 76, 19, 10, 15, 55], ⟨579, true, (3799/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [51, 66, 73, 81, 79, 9, 7], ⟨356, true, (180573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [52, 67, 74, 82, 19, 18, 59], ⟨367, true, (27983/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 65, 79, 20, 78, 1, 37], ⟨567, true, (133021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 62, 78, 6, 14, 10, 58], ⟨569, true, (163597/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (163597/1000000)⟩, ⟨567, true, (133021/1000000)⟩, ⟨367, true, (27983/250000)⟩, ⟨356, true, (180573/500000)⟩, ⟨579, true, (3799/25000)⟩, ⟨349, true, (311277/1000000)⟩, ⟨479, true, (125277/1000000)⟩, ⟨36, true, (138933/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 63, 79, 7, 14, 62, 25], ⟨679, true, (133817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 9, 80, 81, 88, 14, 13], ⟨236, true, (16009/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 66, 75, 23, 87, 9, 82], ⟨67, true, (98673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [51, 67, 76, 24, 74, 12, 62], ⟨179, true, (65669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 67, 76, 2, 23, 9, 39], ⟨469, true, (193051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [47, 11, 67, 72, 92, 22, 89], ⟨27, true, (5607/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 12, 68, 73, 18, 24, 77], ⟨127, true, (8439/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 8, 9, 71, 73, 68, 17], ⟨478, true, (60567/500000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (60567/500000)⟩, ⟨127, true, (8439/25000)⟩, ⟨27, true, (5607/40000)⟩, ⟨469, true, (193051/1000000)⟩, ⟨179, true, (65669/500000)⟩, ⟨67, true, (98673/1000000)⟩, ⟨236, true, (16009/100000)⟩, ⟨679, true, (133817/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 65, 66, 9, 91, 15, 90], ⟨37, true, (154733/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [47, 66, 67, 10, 22, 7, 85], ⟨237, true, (130119/1000000)⟩⟩, ⟨.polynomial 26, [25, 65], ⟨259, true, (257679/1000000)⟩⟩, ⟨.polynomial 27, [29, 54], ⟨249, true, (440547/1000000)⟩⟩, ⟨.polynomial 29, [6, 93, 86], ⟨24, true, (13047/40000)⟩⟩, ⟨.polynomial 30, [47, 90, 8], ⟨49, true, (20547/50000)⟩⟩, ⟨.polynomial 31, [94, 91, 14], ⟨59, true, (349597/1000000)⟩⟩, ⟨.polynomial 32, [12, 92, 14], ⟨79, true, (32549/100000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (32549/100000)⟩, ⟨59, true, (349597/1000000)⟩, ⟨49, true, (20547/50000)⟩, ⟨24, true, (13047/40000)⟩, ⟨249, true, (440547/1000000)⟩, ⟨259, true, (257679/1000000)⟩, ⟨237, true, (130119/1000000)⟩, ⟨37, true, (154733/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨79, true, (32549/100000)⟩, ⟨59, true, (349597/1000000)⟩, ⟨49, true, (20547/50000)⟩, ⟨24, true, (13047/40000)⟩, ⟨249, true, (440547/1000000)⟩, ⟨259, true, (257679/1000000)⟩, ⟨237, true, (130119/1000000)⟩, ⟨37, true, (154733/1000000)⟩, ⟨478, true, (60567/500000)⟩, ⟨127, true, (8439/25000)⟩, ⟨27, true, (5607/40000)⟩, ⟨179, true, (65669/500000)⟩, ⟨236, true, (16009/100000)⟩, ⟨356, true, (180573/500000)⟩, ⟨579, true, (3799/25000)⟩, ⟨124, true, (354521/500000)⟩, ⟨467, true, (3169/31250)⟩, ⟨147, true, (4771/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨167, true, (6299/62500)⟩, ⟨456, true, (18177/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 19, 20, 34, 43, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [6, 55, 46], ⟨235, true, (316119/1000000)⟩⟩, ⟨.polynomial 34, [13, 55, 46], ⟨123, true, (34609/100000)⟩⟩, ⟨.polynomial 35, [48, 46, 16], ⟨359, true, (8449/25000)⟩⟩, ⟨.polynomial 36, [19, 11, 42], ⟨468, true, (157771/500000)⟩⟩, ⟨.polynomial 39, [2, 52, 62, 54, 35], ⟨138, true, (4441/40000)⟩⟩, ⟨.polynomial 5, [3, 46, 58, 52, 32], ⟨139, true, (10871/50000)⟩⟩, ⟨.polynomial 37, [53, 65, 51, 7, 19, 66, 39], ⟨156, true, (87/625)⟩⟩, ⟨.polynomial 38, [72, 61, 20, 75, 69, 5, 34], ⟨36, true, (69487/500000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (69487/500000)⟩, ⟨156, true, (87/625)⟩, ⟨139, true, (10871/50000)⟩, ⟨138, true, (4441/40000)⟩, ⟨468, true, (157771/500000)⟩, ⟨359, true, (8449/25000)⟩, ⟨123, true, (34609/100000)⟩, ⟨235, true, (316119/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 14, [71, 5, 8, 59, 10, 54, 43], ⟨479, true, (62663/500000)⟩⟩, ⟨.polynomial 24, [58, 53, 0], ⟨349, true, (155663/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [48, 66, 73, 20, 11, 15, 52], ⟨579, true, (30411/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [48, 63, 70, 78, 76, 10, 8], ⟨356, true, (180611/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [49, 64, 71, 79, 19, 18, 56], ⟨367, true, (5597/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [49, 62, 76, 20, 75, 1, 35], ⟨567, true, (133031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 59, 75, 6, 15, 11, 55], ⟨569, true, (6547/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 60, 76, 7, 15, 59, 26], ⟨679, true, (133833/1000000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (133833/1000000)⟩, ⟨569, true, (6547/40000)⟩, ⟨567, true, (133031/1000000)⟩, ⟨367, true, (5597/50000)⟩, ⟨356, true, (180611/500000)⟩, ⟨579, true, (30411/200000)⟩, ⟨349, true, (155663/500000)⟩, ⟨479, true, (62663/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 9, 77, 78, 85, 15, 14], ⟨236, true, (160103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [49, 10, 78, 79, 20, 74, 32], ⟨246, true, (349547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [48, 64, 73, 24, 85, 10, 80], ⟨67, true, (49339/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [49, 65, 74, 25, 72, 13, 60], ⟨179, true, (131339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 65, 74, 3, 24, 10, 39], ⟨469, true, (96529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [49, 41, 75, 3, 47, 64, 45], ⟨568, false, (727029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 39, 31, 78, 80, 70, 17], ⟨378, true, (1483/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [48, 14, 67, 72, 92, 26, 89], ⟨27, true, (8761/62500)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (8761/62500)⟩, ⟨378, true, (1483/15625)⟩, ⟨568, false, (727029/1000000)⟩, ⟨469, true, (96529/500000)⟩, ⟨179, true, (131339/1000000)⟩, ⟨67, true, (49339/500000)⟩, ⟨246, true, (349547/1000000)⟩, ⟨236, true, (160103/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 10, 11, 70, 72, 67, 20], ⟨478, true, (7571/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 64, 65, 11, 90, 17, 89], ⟨37, true, (77369/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 65, 66, 12, 25, 9, 84], ⟨237, true, (32531/250000)⟩⟩, ⟨.polynomial 26, [28, 64], ⟨259, true, (4029/15625)⟩⟩, ⟨.polynomial 30, [46, 87, 7], ⟨49, true, (410947/1000000)⟩⟩, ⟨.polynomial 31, [91, 88, 14], ⟨59, true, (13987/40000)⟩⟩, ⟨.polynomial 32, [11, 89, 14], ⟨79, true, (325511/1000000)⟩⟩, ⟨.polynomial 33, [4, 86, 77], ⟨235, true, (79031/250000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (79031/250000)⟩, ⟨79, true, (325511/1000000)⟩, ⟨59, true, (13987/40000)⟩, ⟨49, true, (410947/1000000)⟩, ⟨259, true, (4029/15625)⟩, ⟨237, true, (32531/250000)⟩, ⟨37, true, (77369/500000)⟩, ⟨478, true, (7571/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨235, true, (79031/250000)⟩, ⟨79, true, (325511/1000000)⟩, ⟨59, true, (13987/40000)⟩, ⟨49, true, (410947/1000000)⟩, ⟨259, true, (4029/15625)⟩, ⟨237, true, (32531/250000)⟩, ⟨37, true, (77369/500000)⟩, ⟨478, true, (7571/62500)⟩, ⟨27, true, (8761/62500)⟩, ⟨378, true, (1483/15625)⟩, ⟨568, false, (727029/1000000)⟩, ⟨179, true, (131339/1000000)⟩, ⟨236, true, (160103/1000000)⟩, ⟨356, true, (180611/500000)⟩, ⟨579, true, (30411/200000)⟩, ⟨249, true, (440547/1000000)⟩, ⟨124, true, (354521/500000)⟩, ⟨467, true, (3169/31250)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨167, true, (6299/62500)⟩, ⟨456, true, (18177/125000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 21, 36, 47, 48, 50, 51, 53, 54, 55, 57, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [12, 46, 39], ⟨123, true, (346103/1000000)⟩⟩, ⟨.polynomial 35, [41, 39, 15], ⟨359, true, (67611/200000)⟩⟩, ⟨.polynomial 36, [19, 9, 36], ⟨468, true, (39443/125000)⟩⟩, ⟨.polynomial 37, [44, 53, 42, 5, 16, 54, 31], ⟨156, true, (69609/500000)⟩⟩, ⟨.polynomial 38, [59, 50, 17, 61, 57, 3, 28], ⟨36, true, (17373/125000)⟩⟩, ⟨.polynomial 14, [59, 3, 6, 48, 8, 45, 35], ⟨479, true, (125339/1000000)⟩⟩, ⟨.polynomial 40, [61, 40, 59, 15, 1, 41, 28], ⟨78, true, (48269/500000)⟩⟩, ⟨.polynomial 24, [49, 45, 1], ⟨349, true, (311339/1000000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (311339/1000000)⟩, ⟨78, true, (48269/500000)⟩, ⟨479, true, (125339/1000000)⟩, ⟨36, true, (17373/125000)⟩, ⟨156, true, (69609/500000)⟩, ⟨468, true, (39443/125000)⟩, ⟨359, true, (67611/200000)⟩, ⟨123, true, (346103/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [41, 56, 62, 16, 10, 12, 45], ⟨579, true, (152091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [41, 53, 59, 65, 64, 9, 7], ⟨356, true, (361243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [41, 52, 64, 16, 63, 0, 31], ⟨567, true, (66517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [40, 50, 63, 6, 13, 9, 47], ⟨569, true, (163699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [41, 51, 64, 7, 13, 50, 23], ⟨679, true, (133837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 9, 65, 66, 71, 13, 12], ⟨236, true, (32021/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [40, 54, 61, 19, 70, 9, 67], ⟨67, true, (98679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 54, 61, 1, 30, 7, 34], ⟨469, true, (9653/50000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (9653/50000)⟩, ⟨67, true, (98679/1000000)⟩, ⟨236, true, (32021/200000)⟩, ⟨679, true, (133837/1000000)⟩, ⟨569, true, (163699/1000000)⟩, ⟨567, true, (66517/500000)⟩, ⟨356, true, (361243/1000000)⟩, ⟨579, true, (152091/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [26, 50, 51, 5, 16, 2, 65], ⟨237, true, (1041/8000)⟩⟩, ⟨.polynomial 26, [19, 49], ⟨259, true, (128957/500000)⟩⟩, ⟨.polynomial 30, [36, 68, 2], ⟨49, true, (410949/1000000)⟩⟩, ⟨.polynomial 31, [72, 69, 7], ⟨59, true, (349699/1000000)⟩⟩, ⟨.polynomial 41, [72, 5, 40], ⟨17, true, (292463/1000000)⟩⟩, ⟨.polynomial 32, [6, 71, 8], ⟨79, true, (81379/250000)⟩⟩, ⟨.polynomial 33, [5, 69, 62], ⟨235, true, (2529/8000)⟩⟩, ⟨.polynomial 34, [9, 69, 62], ⟨123, true, (69221/200000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (69221/200000)⟩, ⟨235, true, (2529/8000)⟩, ⟨79, true, (81379/250000)⟩, ⟨17, true, (292463/1000000)⟩, ⟨59, true, (349699/1000000)⟩, ⟨49, true, (410949/1000000)⟩, ⟨259, true, (128957/500000)⟩, ⟨237, true, (1041/8000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨123, true, (69221/200000)⟩, ⟨235, true, (2529/8000)⟩, ⟨79, true, (81379/250000)⟩, ⟨17, true, (292463/1000000)⟩, ⟨59, true, (349699/1000000)⟩, ⟨49, true, (410949/1000000)⟩, ⟨259, true, (128957/500000)⟩, ⟨356, true, (361243/1000000)⟩, ⟨579, true, (152091/1000000)⟩, ⟨78, true, (48269/500000)⟩, ⟨468, true, (39443/125000)⟩, ⟨27, true, (8761/62500)⟩, ⟨124, true, (354521/500000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5221012227/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (242683201179/500000000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 14, 15, 17, 21, 32, 40, 47, 48, 51, 52, 53, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 35, [25, 23, 8], ⟨359, true, (338091/1000000)⟩⟩, ⟨.polynomial 37, [27, 34, 25, 5, 8, 35, 17], ⟨156, true, (139223/1000000)⟩⟩, ⟨.polynomial 38, [40, 33, 9, 42, 38, 2, 16], ⟨36, true, (69493/500000)⟩⟩, ⟨.polynomial 14, [40, 2, 5, 31, 8, 28, 21], ⟨479, true, (3917/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [24, 36, 41, 15, 8, 10, 26], ⟨579, true, (76051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [24, 34, 38, 44, 43, 6, 4], ⟨356, true, (289/800)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [23, 30, 41, 3, 10, 5, 27], ⟨569, true, (163707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [22, 5, 42, 43, 48, 8, 7], ⟨236, true, (80053/500000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (80053/500000)⟩, ⟨569, true, (163707/1000000)⟩, ⟨356, true, (289/800)⟩, ⟨579, true, (76051/500000)⟩, ⟨479, true, (3917/31250)⟩, ⟨36, true, (69493/500000)⟩, ⟨156, true, (139223/1000000)⟩, ⟨359, true, (338091/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [21, 4, 31, 35, 8, 20, 38], ⟨127, true, (168789/500000)⟩⟩, ⟨.polynomial 31, [45, 42, 2], ⟨59, true, (349707/1000000)⟩⟩, ⟨.polynomial 34, [2, 41, 34], ⟨123, true, (173053/500000)⟩⟩, ⟨.polynomial 35, [36, 34, 6], ⟨359, true, (169051/500000)⟩⟩, ⟨.polynomial 38, [50, 43, 6, 52, 48, 1, 26], ⟨36, true, (138987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [30, 37, 48, 0, 3, 1, 34], ⟨569, true, (16371/100000)⟩⟩, ⟨.polynomial 31, [50, 47, 0], ⟨59, true, (34971/100000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (34971/100000)⟩, ⟨569, true, (16371/100000)⟩, ⟨36, true, (138987/1000000)⟩, ⟨359, true, (169051/500000)⟩, ⟨123, true, (173053/500000)⟩, ⟨59, true, (349707/1000000)⟩, ⟨127, true, (168789/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-34971/100000),[])]
def factor1 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-39443/125000),[])]
def factor2 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-292463/1000000),[])]
def factor3 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-48269/500000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-168789/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (34971/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((34971/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (39443/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((39443/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (292463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((292463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (48269/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((48269/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (168789/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((168789/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232729/500000)), ((31/251),(481619/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(387167/1000000)), ((88279/250000),(161721/250000)), ((410789/1000000),(156699/200000)), ((220043/1000000),(694503/1000000)), ((702049/1000000),1), ((31/251),(64561/125000)), ((31/251),(477507/1000000)), ((732679/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(477507/1000000)⟩, ⟨1,11,false,(64561/125000)⟩, ⟨2,8,true,(388403/1000000)⟩, ⟨3,9,true,(220043/1000000)⟩, ⟨4,6,false,(387167/1000000)⟩, ⟨5,8,true,(410789/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmp.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_bounds p hbox hs hstate34


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((2999419191569/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((562578814279/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-246985189/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11017599293867/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4274218980547/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((4370323949/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17813/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((95814736629453/15750250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7765299519453/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,4,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (2071288247/2520040000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (261382473/787512500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1198235959/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1198235959/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52147477439/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52147477439/63001000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52115481967/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52115481967/63001000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (120758897/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((120758897/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (83259305228999/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((83259305228999/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (261382473/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-261382473/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 43, 38], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [66, 56, 63, 62, 14], ⟨25, true, (210011/1000000)⟩⟩, ⟨.polynomial 2, [63, 29, 61, 32, 3], ⟨37, true, (99877/1000000)⟩⟩, ⟨.polynomial 3, [47, 31, 42, 37, 11], ⟨146, true, (3201/20000)⟩⟩, ⟨.polynomial 4, [45, 32, 43, 35, 12], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 5, [52, 27, 42, 36, 10], ⟨139, true, (104941/500000)⟩⟩, ⟨.polynomial 6, [50, 28, 43, 32, 11], ⟨149, true, (23921/200000)⟩⟩, ⟨.polynomial 7, [64, 45, 60, 50, 6], ⟨27, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨27, true, (102863/1000000)⟩, ⟨149, true, (23921/200000)⟩, ⟨139, true, (104941/500000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (3201/20000)⟩, ⟨37, true, (99877/1000000)⟩, ⟨25, true, (210011/1000000)⟩, ⟨147, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 64, 36, 6, 47, 69, 20], ⟨236, true, (143543/1000000)⟩⟩, ⟨.polynomial 9, [57, 63, 40, 72, 56, 65, 14], ⟨36, true, (61103/500000)⟩⟩, ⟨.polynomial 10, [55, 64, 36, 73, 54, 66, 15], ⟨46, true, (123199/1000000)⟩⟩, ⟨.polynomial 11, [56, 64, 37, 3, 52, 68, 17], ⟨57, true, (140771/1000000)⟩⟩, ⟨.polynomial 12, [57, 64, 38, 74, 56, 67, 17], ⟨49, true, (306903/1000000)⟩⟩, ⟨.polynomial 13, [70, 42, 62, 48, 0, 43, 28], ⟨479, true, (2537/25000)⟩⟩, ⟨.polynomial 14, [70, 8, 65, 45, 69, 42, 28], ⟨569, true, (5741/40000)⟩⟩, ⟨.polynomial 15, [8, 6, 52, 48, 57, 43, 21], ⟨369, true, (71807/500000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (71807/500000)⟩, ⟨569, true, (5741/40000)⟩, ⟨479, true, (2537/25000)⟩, ⟨49, true, (306903/1000000)⟩, ⟨57, true, (140771/1000000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨36, true, (61103/500000)⟩, ⟨236, true, (143543/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 36, 42, 52, 60, 1, 21], ⟨469, true, (165561/1000000)⟩⟩, ⟨.polynomial 17, [9, 74, 60], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 18, [8, 69, 2], ⟨39, true, (17941/50000)⟩⟩, ⟨.polynomial 19, [8, 73, 15], ⟨14, true, (376249/1000000)⟩⟩, ⟨.polynomial 20, [9, 71, 3], ⟨49, true, (1193/3125)⟩⟩, ⟨.polynomial 21, [77, 72, 6], ⟨59, true, (13181/40000)⟩⟩, ⟨.polynomial 22, [13, 61, 50], ⟨123, true, (329543/1000000)⟩⟩, ⟨.polynomial 23, [55, 50, 9], ⟨349, true, (7187/25000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (7187/25000)⟩, ⟨123, true, (329543/1000000)⟩, ⟨59, true, (13181/40000)⟩, ⟨49, true, (1193/3125)⟩, ⟨14, true, (376249/1000000)⟩, ⟨39, true, (17941/50000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨469, true, (165561/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 27], ⟨249, true, (23053/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [43, 68, 82, 17, 5, 69], ⟨147, true, (15003/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [44, 69, 83, 18, 5, 1], ⟨479, true, (52611/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [45, 70, 84, 19, 79, 64, 20], ⟨179, true, (123199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [45, 64, 79, 91, 89, 76, 57], ⟨356, true, (65491/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [46, 65, 80, 92, 87, 74, 52], ⟨456, true, (18083/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [46, 62, 87, 27, 86, 1, 0], ⟨567, true, (25131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 63, 88, 28, 9, 60, 54], ⟨579, true, (35147/250000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (35147/250000)⟩, ⟨567, true, (25131/200000)⟩, ⟨456, true, (18083/125000)⟩, ⟨356, true, (65491/200000)⟩, ⟨179, true, (123199/1000000)⟩, ⟨479, true, (52611/500000)⟩, ⟨147, true, (15003/100000)⟩, ⟨249, true, (23053/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [46, 60, 86, 22, 11, 8, 25], ⟨469, true, (180201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 61, 87, 23, 11, 62, 55], ⟨569, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 62, 88, 24, 83, 61, 6], ⟨679, true, (124801/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 30, 89, 91, 100, 83, 12], ⟨236, true, (152541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [48, 31, 90, 92, 18, 81, 80], ⟨246, true, (339337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [49, 32, 91, 93, 94, 62, 11], ⟨467, true, (25259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 59, 88, 26, 103, 86, 84], ⟨237, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [49, 5, 90, 95, 100, 20], ⟨36, true, (62599/500000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (62599/500000)⟩, ⟨237, true, (22547/200000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339337/1000000)⟩, ⟨236, true, (152541/1000000)⟩, ⟨679, true, (124801/1000000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨36, true, (62599/500000)⟩, ⟨237, true, (22547/200000)⟩, ⟨467, true, (25259/250000)⟩, ⟨246, true, (339337/1000000)⟩, ⟨236, true, (152541/1000000)⟩, ⟨679, true, (124801/1000000)⟩, ⟨569, true, (76269/500000)⟩, ⟨469, true, (180201/1000000)⟩, ⟨579, true, (35147/250000)⟩, ⟨567, true, (25131/200000)⟩, ⟨479, true, (52611/500000)⟩, ⟨59, true, (13181/40000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨46, true, (123199/1000000)⟩, ⟨139, true, (104941/500000)⟩, ⟨146, true, (3201/20000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 18, 22, 29, 34, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 83, 84, 85, 86, 88, 91, 92, 94, 96, 97, 100, 101, 102, 103, 104, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [24, 43, 51, 1, 49, 14, 35], ⟨179, true, (16301/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [24, 42, 51, 5, 55, 48, 40], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [24, 40, 53, 54, 67, 15, 62], ⟨67, true, (9707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [24, 18, 53, 6, 22, 40, 19], ⟨568, false, (727081/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [22, 37, 52, 54, 60, 48, 46], ⟨356, true, (327639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [22, 15, 45, 50, 72, 17, 69], ⟨27, true, (135977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [23, 16, 46, 51, 47, 21, 39], ⟨167, true, (50273/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 39, 41, 16, 70, 7, 69], ⟨37, true, (38243/250000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (38243/250000)⟩, ⟨167, true, (50273/500000)⟩, ⟨27, true, (135977/1000000)⟩, ⟨356, true, (327639/1000000)⟩, ⟨568, false, (727081/1000000)⟩, ⟨67, true, (9707/100000)⟩, ⟨456, true, (18177/125000)⟩, ⟨179, true, (16301/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 40, 42, 17, 64, 12, 63], ⟨237, true, (62203/500000)⟩⟩, ⟨.polynomial 25, [20, 39], ⟨259, true, (24381/100000)⟩⟩, ⟨.polynomial 26, [63, 28], ⟨249, true, (218123/500000)⟩⟩, ⟨.polynomial 27, [13, 4], ⟨124, true, (44277/62500)⟩⟩, ⟨.polynomial 28, [6, 73, 64], ⟨24, true, (321977/1000000)⟩⟩, ⟨.polynomial 29, [26, 70, 20], ⟨49, true, (991/2500)⟩⟩, ⟨.polynomial 30, [74, 71, 20], ⟨59, true, (169269/500000)⟩⟩, ⟨.polynomial 31, [12, 72, 20], ⟨79, true, (314871/1000000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (314871/1000000)⟩, ⟨59, true, (169269/500000)⟩, ⟨49, true, (991/2500)⟩, ⟨24, true, (321977/1000000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (218123/500000)⟩, ⟨259, true, (24381/100000)⟩, ⟨237, true, (62203/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [7, 67, 59], ⟨235, true, (155203/500000)⟩⟩, ⟨.polynomial 33, [21, 67, 58], ⟨123, true, (338541/1000000)⟩⟩, ⟨.polynomial 34, [61, 58, 26], ⟨359, true, (81647/250000)⟩⟩, ⟨.polynomial 1, [86, 4, 83, 82, 45], ⟨25, true, (43341/200000)⟩⟩, ⟨.polynomial 3, [8, 61, 70, 66, 43], ⟨146, true, (162083/1000000)⟩⟩, ⟨.polynomial 5, [3, 56, 70, 65, 41], ⟨139, true, (54143/250000)⟩⟩, ⟨.polynomial 6, [10, 57, 71, 61, 42], ⟨149, true, (60613/500000)⟩⟩, ⟨.polynomial 8, [5, 83, 64, 3, 73, 86, 48], ⟨236, true, (152877/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (152877/1000000)⟩, ⟨149, true, (60613/500000)⟩, ⟨139, true, (54143/250000)⟩, ⟨146, true, (162083/1000000)⟩, ⟨25, true, (43341/200000)⟩, ⟨359, true, (81647/250000)⟩, ⟨123, true, (338541/1000000)⟩, ⟨235, true, (155203/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [78, 83, 63, 89, 12, 84, 44], ⟨46, true, (6241/50000)⟩⟩, ⟨.polynomial 35, [69, 82, 66, 10, 20, 83, 51], ⟨156, true, (134443/1000000)⟩⟩, ⟨.polynomial 36, [89, 76, 21, 92, 86, 8, 46], ⟨36, true, (134361/1000000)⟩⟩, ⟨.polynomial 13, [88, 8, 11, 74, 13, 70, 55], ⟨479, true, (3027/25000)⟩⟩, ⟨.polynomial 14, [88, 6, 85, 72, 13, 69, 55], ⟨569, true, (152857/1000000)⟩⟩, ⟨.polynomial 19, [4, 88, 8], ⟨14, true, (379903/1000000)⟩⟩, ⟨.polynomial 21, [90, 87, 1], ⟨59, true, (338857/1000000)⟩⟩, ⟨.polynomial 22, [7, 81, 72], ⟨123, true, (338877/1000000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (338877/1000000)⟩, ⟨59, true, (338857/1000000)⟩, ⟨14, true, (379903/1000000)⟩, ⟨569, true, (152857/1000000)⟩, ⟨479, true, (3027/25000)⟩, ⟨36, true, (134361/1000000)⟩, ⟨156, true, (134443/1000000)⟩, ⟨46, true, (6241/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [77, 72, 4], ⟨349, true, (7677/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 85, 94, 27, 3, 21], ⟨147, true, (30513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [65, 86, 95, 28, 3, 24, 70], ⟨579, true, (29721/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 83, 92, 100, 98, 18, 16], ⟨356, true, (177959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [65, 81, 97, 28, 96, 0, 34], ⟨567, true, (66161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 78, 96, 10, 6, 18, 72], ⟨569, true, (160559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 79, 97, 11, 22, 78, 37], ⟨679, true, (131879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 13, 98, 99, 106, 22, 7], ⟨236, true, (158281/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (158281/1000000)⟩, ⟨679, true, (131879/1000000)⟩, ⟨569, true, (160559/1000000)⟩, ⟨567, true, (66161/500000)⟩, ⟨356, true, (177959/500000)⟩, ⟨579, true, (29721/200000)⟩, ⟨147, true, (30513/200000)⟩, ⟨349, true, (7677/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (158281/1000000)⟩, ⟨679, true, (131879/1000000)⟩, ⟨569, true, (160559/1000000)⟩, ⟨567, true, (66161/500000)⟩, ⟨579, true, (29721/200000)⟩, ⟨147, true, (30513/200000)⟩, ⟨349, true, (7677/25000)⟩, ⟨59, true, (338857/1000000)⟩, ⟨479, true, (3027/25000)⟩, ⟨36, true, (134361/1000000)⟩, ⟨156, true, (134443/1000000)⟩, ⟨46, true, (6241/50000)⟩, ⟨149, true, (60613/500000)⟩, ⟨139, true, (54143/250000)⟩, ⟨146, true, (162083/1000000)⟩, ⟨359, true, (81647/250000)⟩, ⟨235, true, (155203/500000)⟩, ⟨24, true, (321977/1000000)⟩, ⟨124, true, (44277/62500)⟩, ⟨249, true, (218123/500000)⟩, ⟨237, true, (62203/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 19, 21, 23, 27, 28, 29, 31, 38, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [30, 10, 61, 62, 17, 57, 18], ⟨246, true, (174133/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [31, 11, 62, 63, 64, 44, 6], ⟨467, true, (101393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [31, 49, 57, 22, 69, 11, 64], ⟨67, true, (24527/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [32, 50, 58, 23, 56, 16, 43], ⟨179, true, (65617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [32, 50, 58, 4, 23, 10, 16], ⟨469, true, (47951/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [32, 19, 59, 4, 30, 47, 27], ⟨568, false, (181759/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [30, 44, 58, 60, 22, 54, 21], ⟨356, true, (356091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [30, 15, 52, 56, 76, 24, 73], ⟨27, true, (139703/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (139703/1000000)⟩, ⟨356, true, (356091/1000000)⟩, ⟨568, false, (181759/250000)⟩, ⟨469, true, (47951/250000)⟩, ⟨179, true, (65617/500000)⟩, ⟨67, true, (24527/250000)⟩, ⟨467, true, (101393/1000000)⟩, ⟨246, true, (174133/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 16, 53, 57, 54, 22, 46], ⟨167, true, (4031/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 46, 48, 12, 74, 18, 73], ⟨37, true, (38537/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 47, 49, 13, 26, 10, 68], ⟨237, true, (3229/25000)⟩⟩, ⟨.polynomial 25, [18, 46], ⟨259, true, (125357/500000)⟩⟩, ⟨.polynomial 26, [30, 36], ⟨249, true, (222659/500000)⟩⟩, ⟨.polynomial 27, [11, 4], ⟨124, true, (354509/500000)⟩⟩, ⟨.polynomial 28, [6, 77, 70], ⟨24, true, (325703/1000000)⟩⟩, ⟨.polynomial 29, [26, 74, 10], ⟨49, true, (51203/125000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (51203/125000)⟩, ⟨24, true, (325703/1000000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (222659/500000)⟩, ⟨259, true, (125357/500000)⟩, ⟨237, true, (3229/25000)⟩, ⟨37, true, (38537/250000)⟩, ⟨167, true, (4031/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [78, 75, 18], ⟨59, true, (346559/1000000)⟩⟩, ⟨.polynomial 31, [14, 76, 18], ⟨79, true, (322987/1000000)⟩⟩, ⟨.polynomial 32, [7, 73, 65], ⟨235, true, (7879/25000)⟩⟩, ⟨.polynomial 33, [19, 73, 65], ⟨123, true, (344281/1000000)⟩⟩, ⟨.polynomial 34, [67, 65, 24], ⟨359, true, (66921/200000)⟩⟩, ⟨.polynomial 3, [7, 67, 75, 71, 49], ⟨146, true, (81083/500000)⟩⟩, ⟨.polynomial 5, [2, 62, 75, 70, 48], ⟨139, true, (217217/1000000)⟩⟩, ⟨.polynomial 6, [9, 63, 76, 67, 49], ⟨149, true, (30323/250000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (30323/250000)⟩, ⟨139, true, (217217/1000000)⟩, ⟨146, true, (81083/500000)⟩, ⟨359, true, (66921/200000)⟩, ⟨123, true, (344281/1000000)⟩, ⟨235, true, (7879/25000)⟩, ⟨79, true, (322987/1000000)⟩, ⟨59, true, (346559/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [81, 85, 68, 91, 10, 86, 50], ⟨46, true, (62443/500000)⟩⟩, ⟨.polynomial 35, [73, 84, 71, 8, 18, 85, 56], ⟨156, true, (138543/1000000)⟩⟩, ⟨.polynomial 36, [91, 80, 19, 94, 88, 6, 52], ⟨36, true, (69101/500000)⟩⟩, ⟨.polynomial 13, [90, 6, 9, 78, 11, 74, 60], ⟨479, true, (124477/1000000)⟩⟩, ⟨.polynomial 19, [3, 89, 6], ⟨14, true, (95013/250000)⟩⟩, ⟨.polynomial 23, [78, 74, 1], ⟨349, true, (310477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [66, 86, 93, 22, 1, 16], ⟨147, true, (38167/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [67, 87, 94, 23, 14, 19, 72], ⟨579, true, (150653/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (150653/1000000)⟩, ⟨147, true, (38167/250000)⟩, ⟨349, true, (310477/1000000)⟩, ⟨14, true, (95013/250000)⟩, ⟨479, true, (124477/1000000)⟩, ⟨36, true, (69101/500000)⟩, ⟨156, true, (138543/1000000)⟩, ⟨46, true, (62443/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (150653/1000000)⟩, ⟨147, true, (38167/250000)⟩, ⟨349, true, (310477/1000000)⟩, ⟨479, true, (124477/1000000)⟩, ⟨36, true, (69101/500000)⟩, ⟨156, true, (138543/1000000)⟩, ⟨46, true, (62443/500000)⟩, ⟨149, true, (30323/250000)⟩, ⟨139, true, (217217/1000000)⟩, ⟨146, true, (81083/500000)⟩, ⟨359, true, (66921/200000)⟩, ⟨123, true, (344281/1000000)⟩, ⟨235, true, (7879/25000)⟩, ⟨79, true, (322987/1000000)⟩, ⟨59, true, (346559/1000000)⟩, ⟨24, true, (325703/1000000)⟩, ⟨124, true, (354509/500000)⟩, ⟨249, true, (222659/500000)⟩, ⟨237, true, (3229/25000)⟩, ⟨37, true, (38537/250000)⟩, ⟨179, true, (65617/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 28, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [35, 52, 59, 67, 65, 12, 10], ⟨356, true, (5631/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [35, 50, 64, 20, 63, 0, 22], ⟨567, true, (132899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [34, 48, 63, 6, 16, 12, 42], ⟨569, true, (81387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [35, 49, 64, 7, 16, 48, 23], ⟨679, true, (133413/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [34, 9, 65, 66, 73, 16, 15], ⟨236, true, (159713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [35, 10, 66, 67, 20, 62, 21], ⟨246, true, (174699/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [36, 11, 67, 68, 69, 49, 7], ⟨467, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [36, 54, 62, 25, 74, 11, 69], ⟨67, true, (49291/500000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (49291/500000)⟩, ⟨467, true, (101407/1000000)⟩, ⟨246, true, (174699/500000)⟩, ⟨236, true, (159713/1000000)⟩, ⟨679, true, (133413/1000000)⟩, ⟨569, true, (81387/500000)⟩, ⟨567, true, (132899/1000000)⟩, ⟨356, true, (5631/15625)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [37, 55, 63, 26, 61, 16, 48], ⟨179, true, (65657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [37, 55, 63, 4, 26, 11, 16], ⟨469, true, (193609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [37, 19, 64, 4, 35, 52, 32], ⟨568, false, (72703/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [35, 49, 63, 65, 23, 59, 21], ⟨356, true, (72111/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [35, 15, 57, 61, 81, 27, 78], ⟨27, true, (140123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 16, 58, 62, 59, 22, 51], ⟨167, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 51, 53, 12, 79, 18, 78], ⟨37, true, (1933/12500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [4, 52, 54, 13, 27, 10, 73], ⟨237, true, (129951/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (129951/1000000)⟩, ⟨37, true, (1933/12500)⟩, ⟨167, true, (6299/62500)⟩, ⟨27, true, (140123/1000000)⟩, ⟨356, true, (72111/200000)⟩, ⟨568, false, (72703/100000)⟩, ⟨469, true, (193609/1000000)⟩, ⟨179, true, (65657/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [30, 51], ⟨259, true, (256413/1000000)⟩⟩, ⟨.polynomial 26, [33, 41], ⟨249, true, (222843/500000)⟩⟩, ⟨.polynomial 27, [11, 4], ⟨124, true, (709041/1000000)⟩⟩, ⟨.polynomial 28, [6, 82, 75], ⟨24, true, (326123/1000000)⟩⟩, ⟨.polynomial 29, [26, 79, 10], ⟨49, true, (82299/200000)⟩⟩, ⟨.polynomial 30, [83, 80, 18], ⟨59, true, (174387/500000)⟩⟩, ⟨.polynomial 31, [14, 81, 18], ⟨79, true, (64999/200000)⟩⟩, ⟨.polynomial 32, [7, 78, 70], ⟨235, true, (315951/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (315951/1000000)⟩, ⟨79, true, (64999/200000)⟩, ⟨59, true, (174387/500000)⟩, ⟨49, true, (82299/200000)⟩, ⟨24, true, (326123/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨249, true, (222843/500000)⟩, ⟨259, true, (256413/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [19, 78, 70], ⟨123, true, (345713/1000000)⟩⟩, ⟨.polynomial 34, [72, 70, 25], ⟨359, true, (336653/1000000)⟩⟩, ⟨.polynomial 3, [7, 72, 80, 76, 54], ⟨146, true, (162169/1000000)⟩⟩, ⟨.polynomial 5, [2, 67, 80, 75, 53], ⟨139, true, (108689/500000)⟩⟩, ⟨.polynomial 6, [9, 68, 81, 72, 54], ⟨149, true, (24259/200000)⟩⟩, ⟨.polynomial 10, [86, 90, 73, 96, 10, 91, 55], ⟨46, true, (124889/1000000)⟩⟩, ⟨.polynomial 35, [78, 89, 76, 8, 18, 90, 61], ⟨156, true, (69647/500000)⟩⟩, ⟨.polynomial 36, [96, 85, 19, 99, 93, 6, 57], ⟨36, true, (27773/200000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (27773/200000)⟩, ⟨156, true, (69647/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨139, true, (108689/500000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨359, true, (336653/1000000)⟩, ⟨123, true, (345713/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (27773/200000)⟩, ⟨156, true, (69647/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨139, true, (108689/500000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨359, true, (336653/1000000)⟩, ⟨123, true, (345713/1000000)⟩, ⟨235, true, (315951/1000000)⟩, ⟨79, true, (64999/200000)⟩, ⟨59, true, (174387/500000)⟩, ⟨49, true, (82299/200000)⟩, ⟨24, true, (326123/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨249, true, (222843/500000)⟩, ⟨259, true, (256413/1000000)⟩, ⟨237, true, (129951/1000000)⟩, ⟨37, true, (1933/12500)⟩, ⟨167, true, (6299/62500)⟩, ⟨27, true, (140123/1000000)⟩, ⟨568, false, (72703/100000)⟩, ⟨179, true, (65657/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [62, 6, 9, 50, 11, 47, 34], ⟨479, true, (15647/125000)⟩⟩, ⟨.polynomial 19, [3, 61, 6], ⟨14, true, (190029/500000)⟩⟩, ⟨.polynomial 23, [51, 47, 1], ⟨349, true, (38897/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [40, 58, 65, 22, 1, 16], ⟨147, true, (4771/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [41, 59, 66, 23, 14, 19, 46], ⟨579, true, (75881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [41, 56, 63, 71, 69, 13, 11], ⟨356, true, (72253/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [41, 55, 68, 23, 67, 0, 28], ⟨567, true, (13303/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [40, 53, 67, 7, 17, 13, 48], ⟨569, true, (81687/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (81687/500000)⟩, ⟨567, true, (13303/100000)⟩, ⟨356, true, (72253/200000)⟩, ⟨579, true, (75881/500000)⟩, ⟨147, true, (4771/31250)⟩, ⟨349, true, (38897/125000)⟩, ⟨14, true, (190029/500000)⟩, ⟨479, true, (15647/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [41, 54, 68, 8, 17, 53, 29], ⟨679, true, (16719/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 10, 69, 70, 77, 17, 16], ⟨236, true, (80013/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [41, 11, 70, 71, 72, 54, 6], ⟨467, true, (3169/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [41, 58, 65, 27, 77, 11, 72], ⟨67, true, (12333/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [42, 59, 66, 28, 64, 16, 53], ⟨179, true, (65667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 59, 66, 3, 27, 10, 16], ⟨469, true, (193761/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [39, 53, 65, 67, 22, 62, 20], ⟨356, true, (361437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [39, 14, 60, 64, 83, 27, 80], ⟨27, true, (14017/100000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (14017/100000)⟩, ⟨356, true, (361437/1000000)⟩, ⟨469, true, (193761/1000000)⟩, ⟨179, true, (65667/500000)⟩, ⟨67, true, (12333/125000)⟩, ⟨467, true, (3169/31250)⟩, ⟨236, true, (80013/500000)⟩, ⟨679, true, (16719/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [36, 54, 56, 9, 80, 16, 79], ⟨37, true, (38681/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [37, 55, 57, 10, 25, 7, 74], ⟨237, true, (130093/1000000)⟩⟩, ⟨.polynomial 25, [28, 54], ⟨259, true, (64513/250000)⟩⟩, ⟨.polynomial 26, [32, 44], ⟨249, true, (4457/10000)⟩⟩, ⟨.polynomial 27, [9, 38], ⟨124, true, (354521/500000)⟩⟩, ⟨.polynomial 28, [5, 83, 76], ⟨24, true, (32617/100000)⟩⟩, ⟨.polynomial 29, [24, 80, 8], ⟨49, true, (8233/20000)⟩⟩, ⟨.polynomial 30, [84, 81, 15], ⟨59, true, (174687/500000)⟩⟩]
def state20 : List Endpoint := [⟨59, true, (174687/500000)⟩, ⟨49, true, (8233/20000)⟩, ⟨24, true, (32617/100000)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (4457/10000)⟩, ⟨259, true, (64513/250000)⟩, ⟨237, true, (130093/1000000)⟩, ⟨37, true, (38681/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [12, 82, 15], ⟨79, true, (40677/125000)⟩⟩, ⟨.polynomial 32, [7, 79, 72], ⟨235, true, (316093/1000000)⟩⟩, ⟨.polynomial 33, [16, 79, 72], ⟨123, true, (173013/500000)⟩⟩, ⟨.polynomial 34, [74, 72, 22], ⟨359, true, (168881/500000)⟩⟩, ⟨.polynomial 5, [1, 69, 80, 76, 55], ⟨139, true, (217413/1000000)⟩⟩, ⟨.polynomial 35, [77, 87, 75, 5, 14, 88, 61], ⟨156, true, (139461/1000000)⟩⟩, ⟨.polynomial 36, [94, 83, 15, 97, 91, 3, 57], ⟨36, true, (138999/1000000)⟩⟩, ⟨.polynomial 13, [93, 3, 6, 81, 8, 78, 65], ⟨479, true, (12537/100000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (12537/100000)⟩, ⟨36, true, (138999/1000000)⟩, ⟨156, true, (139461/1000000)⟩, ⟨139, true, (217413/1000000)⟩, ⟨359, true, (168881/500000)⟩, ⟨123, true, (173013/500000)⟩, ⟨235, true, (316093/1000000)⟩, ⟨79, true, (40677/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (12537/100000)⟩, ⟨36, true, (138999/1000000)⟩, ⟨156, true, (139461/1000000)⟩, ⟨139, true, (217413/1000000)⟩, ⟨359, true, (168881/500000)⟩, ⟨123, true, (173013/500000)⟩, ⟨235, true, (316093/1000000)⟩, ⟨79, true, (40677/125000)⟩, ⟨59, true, (174687/500000)⟩, ⟨24, true, (32617/100000)⟩, ⟨124, true, (354521/500000)⟩, ⟨249, true, (4457/10000)⟩, ⟨259, true, (64513/250000)⟩, ⟨237, true, (130093/1000000)⟩, ⟨37, true, (38681/250000)⟩, ⟨27, true, (14017/100000)⟩, ⟨179, true, (65667/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨146, true, (162169/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 34, 35, 37, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [46, 42, 0], ⟨349, true, (31137/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [36, 53, 60, 16, 9, 13, 41], ⟨579, true, (38019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [36, 50, 57, 65, 63, 8, 6], ⟨356, true, (180783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [36, 49, 62, 17, 61, 0, 23], ⟨567, true, (133069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [35, 47, 61, 5, 12, 8, 43], ⟨569, true, (32723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [36, 48, 62, 6, 12, 47, 21], ⟨679, true, (133823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [35, 8, 63, 64, 71, 12, 11], ⟨236, true, (16009/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [36, 9, 64, 65, 16, 60, 17], ⟨246, true, (69913/200000)⟩⟩]
def state22 : List Endpoint := [⟨246, true, (69913/200000)⟩, ⟨236, true, (16009/100000)⟩, ⟨679, true, (133823/1000000)⟩, ⟨569, true, (32723/200000)⟩, ⟨567, true, (133069/1000000)⟩, ⟨356, true, (180783/500000)⟩, ⟨579, true, (38019/250000)⟩, ⟨349, true, (31137/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [36, 52, 59, 21, 71, 9, 66], ⟨67, true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [37, 53, 60, 22, 58, 12, 48], ⟨179, true, (65669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [37, 53, 60, 3, 21, 9, 28], ⟨469, true, (193791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,8, false⟩, [37, 30, 61, 3, 35, 52, 32], ⟨568, false, (727029/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [35, 49, 60, 62, 18, 57, 16], ⟨356, true, (361739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [35, 13, 55, 59, 78, 22, 75], ⟨27, true, (5607/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [2, 50, 52, 10, 75, 15, 74], ⟨37, true, (77371/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [3, 51, 53, 11, 21, 8, 69], ⟨237, true, (130119/1000000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (130119/1000000)⟩, ⟨37, true, (77371/500000)⟩, ⟨27, true, (5607/40000)⟩, ⟨356, true, (361739/1000000)⟩, ⟨568, false, (727029/1000000)⟩, ⟨469, true, (193791/1000000)⟩, ⟨179, true, (65669/500000)⟩, ⟨67, true, (98681/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [24, 50], ⟨259, true, (4039/15625)⟩⟩, ⟨.polynomial 26, [27, 40], ⟨249, true, (445701/1000000)⟩⟩, ⟨.polynomial 28, [4, 77, 70], ⟨24, true, (13047/40000)⟩⟩, ⟨.polynomial 29, [36, 74, 8], ⟨49, true, (2573/6250)⟩⟩, ⟨.polynomial 30, [78, 75, 15], ⟨59, true, (69923/200000)⟩⟩, ⟨.polynomial 31, [12, 76, 15], ⟨79, true, (5086/15625)⟩⟩, ⟨.polynomial 32, [6, 73, 66], ⟨235, true, (316119/1000000)⟩⟩, ⟨.polynomial 33, [16, 73, 66], ⟨123, true, (34609/100000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (34609/100000)⟩, ⟨235, true, (316119/1000000)⟩, ⟨79, true, (5086/15625)⟩, ⟨59, true, (69923/200000)⟩, ⟨49, true, (2573/6250)⟩, ⟨24, true, (13047/40000)⟩, ⟨249, true, (445701/1000000)⟩, ⟨259, true, (4039/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [68, 66, 22], ⟨359, true, (84519/250000)⟩⟩, ⟨.polynomial 5, [1, 64, 74, 70, 50], ⟨139, true, (10871/50000)⟩⟩, ⟨.polynomial 35, [71, 81, 69, 5, 13, 82, 56], ⟨156, true, (69761/500000)⟩⟩, ⟨.polynomial 36, [88, 77, 14, 91, 85, 3, 52], ⟨36, true, (869/6250)⟩⟩, ⟨.polynomial 13, [87, 3, 6, 75, 8, 72, 60], ⟨479, true, (62709/500000)⟩⟩, ⟨.polynomial 23, [75, 71, 0], ⟨349, true, (155709/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [65, 82, 89, 16, 9, 13, 70], ⟨579, true, (38043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [64, 77, 90, 16, 89, 18, 51], ⟨567, true, (13309/100000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (13309/100000)⟩, ⟨579, true, (38043/250000)⟩, ⟨349, true, (155709/500000)⟩, ⟨479, true, (62709/500000)⟩, ⟨36, true, (869/6250)⟩, ⟨156, true, (69761/500000)⟩, ⟨139, true, (10871/50000)⟩, ⟨359, true, (84519/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨567, true, (13309/100000)⟩, ⟨579, true, (38043/250000)⟩, ⟨349, true, (155709/500000)⟩, ⟨479, true, (62709/500000)⟩, ⟨36, true, (869/6250)⟩, ⟨156, true, (69761/500000)⟩, ⟨139, true, (10871/50000)⟩, ⟨359, true, (84519/250000)⟩, ⟨123, true, (34609/100000)⟩, ⟨235, true, (316119/1000000)⟩, ⟨79, true, (5086/15625)⟩, ⟨59, true, (69923/200000)⟩, ⟨24, true, (13047/40000)⟩, ⟨249, true, (445701/1000000)⟩, ⟨237, true, (130119/1000000)⟩, ⟨568, false, (727029/1000000)⟩, ⟨179, true, (65669/500000)⟩, ⟨124, true, (354521/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨456, true, (18177/125000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (120758897/251000000)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 22, 42, 49, 50, 52, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [28, 39, 52, 4, 11, 7, 36], ⟨569, true, (163693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [29, 40, 53, 5, 11, 39, 17], ⟨679, true, (133839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [28, 7, 54, 55, 62, 11, 10], ⟨236, true, (160103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [28, 43, 50, 17, 61, 7, 56], ⟨67, true, (49343/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [29, 44, 51, 18, 49, 10, 40], ⟨179, true, (131339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [29, 44, 51, 2, 18, 7, 24], ⟨469, true, (193797/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [28, 40, 50, 52, 15, 47, 13], ⟨356, true, (45227/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [28, 10, 45, 49, 67, 19, 64], ⟨27, true, (8761/62500)⟩⟩]
def state26 : List Endpoint := [⟨27, true, (8761/62500)⟩, ⟨356, true, (45227/125000)⟩, ⟨469, true, (193797/1000000)⟩, ⟨179, true, (131339/1000000)⟩, ⟨67, true, (49343/500000)⟩, ⟨236, true, (160103/1000000)⟩, ⟨679, true, (133839/1000000)⟩, ⟨569, true, (163693/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [23, 41, 43, 8, 64, 12, 63], ⟨37, true, (154747/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [24, 42, 44, 9, 18, 6, 58], ⟨237, true, (32531/250000)⟩⟩, ⟨.polynomial 25, [21, 41], ⟨259, true, (129337/500000)⟩⟩, ⟨.polynomial 29, [29, 61, 5], ⟨49, true, (205843/500000)⟩⟩, ⟨.polynomial 30, [65, 62, 11], ⟨59, true, (349693/1000000)⟩⟩, ⟨.polynomial 31, [9, 63, 11], ⟨79, true, (13021/40000)⟩⟩, ⟨.polynomial 32, [4, 61, 54], ⟨235, true, (79031/250000)⟩⟩, ⟨.polynomial 33, [12, 61, 54], ⟨123, true, (346103/1000000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (346103/1000000)⟩, ⟨235, true, (79031/250000)⟩, ⟨79, true, (13021/40000)⟩, ⟨59, true, (349693/1000000)⟩, ⟨49, true, (205843/500000)⟩, ⟨259, true, (129337/500000)⟩, ⟨237, true, (32531/250000)⟩, ⟨37, true, (154747/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [56, 54, 17], ⟨359, true, (84543/250000)⟩⟩, ⟨.polynomial 35, [58, 67, 56, 4, 10, 68, 44], ⟨156, true, (139539/1000000)⟩⟩, ⟨.polynomial 36, [74, 64, 11, 77, 71, 2, 41], ⟨36, true, (2781/20000)⟩⟩, ⟨.polynomial 13, [73, 2, 5, 62, 7, 59, 48], ⟨479, true, (15679/125000)⟩⟩, ⟨.polynomial 23, [62, 58, 0], ⟨349, true, (38929/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [53, 69, 75, 13, 8, 10, 58], ⟨579, true, (9513/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 64, 76, 13, 75, 15, 42], ⟨567, true, (133099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 62, 75, 4, 10, 6, 59], ⟨569, true, (81859/500000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (81859/500000)⟩, ⟨567, true, (133099/1000000)⟩, ⟨579, true, (9513/62500)⟩, ⟨349, true, (38929/125000)⟩, ⟨479, true, (15679/125000)⟩, ⟨36, true, (2781/20000)⟩, ⟨156, true, (139539/1000000)⟩, ⟨359, true, (84543/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 63, 76, 5, 10, 62, 19], ⟨679, true, (66921/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 7, 77, 78, 85, 10, 9], ⟨236, true, (32021/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [51, 66, 73, 16, 84, 7, 79], ⟨67, true, (98687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 66, 73, 1, 40, 6, 46], ⟨469, true, (193799/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [50, 62, 72, 74, 13, 69, 11], ⟨356, true, (361837/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [44, 62, 64, 6, 14, 3, 78], ⟨237, true, (1041/8000)⟩⟩, ⟨.polynomial 25, [17, 61], ⟨259, true, (64683/250000)⟩⟩, ⟨.polynomial 29, [49, 81, 3], ⟨49, true, (51461/125000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (51461/125000)⟩, ⟨259, true, (64683/250000)⟩, ⟨237, true, (1041/8000)⟩, ⟨356, true, (361837/1000000)⟩, ⟨469, true, (193799/1000000)⟩, ⟨67, true, (98687/1000000)⟩, ⟨236, true, (32021/200000)⟩, ⟨679, true, (66921/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨49, true, (51461/125000)⟩, ⟨259, true, (64683/250000)⟩, ⟨237, true, (1041/8000)⟩, ⟨356, true, (361837/1000000)⟩, ⟨67, true, (98687/1000000)⟩, ⟨236, true, (32021/200000)⟩, ⟨679, true, (66921/500000)⟩, ⟨569, true, (81859/500000)⟩, ⟨579, true, (9513/62500)⟩, ⟨27, true, (8761/62500)⟩, ⟨179, true, (131339/1000000)⟩, ⟨249, true, (445701/1000000)⟩, ⟨124, true, (354521/500000)⟩, ⟨46, true, (124889/1000000)⟩, ⟨149, true, (24259/200000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (1198235959/2500000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52115481967/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (83259305228999/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 10, 24, 27, 45, 49, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [41, 38, 7], ⟨59, true, (174859/500000)⟩⟩, ⟨.polynomial 31, [5, 39, 7], ⟨79, true, (325529/1000000)⟩⟩, ⟨.polynomial 32, [4, 38, 31], ⟨235, true, (2529/8000)⟩⟩, ⟨.polynomial 33, [8, 38, 31], ⟨123, true, (69221/200000)⟩⟩, ⟨.polynomial 34, [33, 31, 12], ⟨359, true, (10569/31250)⟩⟩, ⟨.polynomial 35, [35, 43, 33, 4, 8, 44, 25], ⟨156, true, (27909/200000)⟩⟩, ⟨.polynomial 36, [49, 41, 9, 50, 47, 2, 23], ⟨36, true, (139053/1000000)⟩⟩, ⟨.polynomial 13, [49, 2, 5, 39, 7, 36, 29], ⟨479, true, (125437/1000000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (125437/1000000)⟩, ⟨36, true, (139053/1000000)⟩, ⟨156, true, (27909/200000)⟩, ⟨359, true, (10569/31250)⟩, ⟨123, true, (69221/200000)⟩, ⟨235, true, (2529/8000)⟩, ⟨79, true, (325529/1000000)⟩, ⟨59, true, (174859/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [39, 35, 0], ⟨349, true, (311437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [32, 46, 51, 18, 8, 10, 35], ⟨579, true, (7611/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [31, 38, 50, 3, 9, 5, 35], ⟨569, true, (163727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [32, 39, 51, 4, 9, 38, 21], ⟨679, true, (133843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [31, 6, 52, 53, 57, 9, 8], ⟨236, true, (80053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [31, 41, 48, 0, 24, 4, 27], ⟨469, true, (969/5000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [30, 38, 47, 49, 11, 44, 9], ⟨356, true, (72369/200000)⟩⟩, ⟨.polynomial 29, [28, 53, 1], ⟨49, true, (411689/1000000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (411689/1000000)⟩, ⟨356, true, (72369/200000)⟩, ⟨469, true, (969/5000)⟩, ⟨236, true, (80053/500000)⟩, ⟨679, true, (133843/1000000)⟩, ⟨569, true, (163727/1000000)⟩, ⟨579, true, (7611/50000)⟩, ⟨349, true, (311437/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨49, true, (411689/1000000)⟩, ⟨356, true, (72369/200000)⟩, ⟨236, true, (80053/500000)⟩, ⟨679, true, (133843/1000000)⟩, ⟨569, true, (163727/1000000)⟩, ⟨579, true, (7611/50000)⟩, ⟨67, true, (98687/1000000)⟩, ⟨124, true, (354521/500000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52147477439/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 20, 28, 31, 33, 37, 38, 41, 43, 44, 45, 47, 48, 50, 51, 54, 56, 57, 58, 59, 60] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [22, 20, 4], ⟨59, true, (349727/1000000)⟩⟩, ⟨.polynomial 31, [7, 21, 4], ⟨79, true, (32553/100000)⟩⟩, ⟨.polynomial 33, [4, 21, 16], ⟨123, true, (173053/500000)⟩⟩, ⟨.polynomial 34, [18, 16, 8], ⟨359, true, (16911/50000)⟩⟩, ⟨.polynomial 36, [28, 23, 5, 29, 26, 1, 13], ⟨36, true, (69527/500000)⟩⟩, ⟨.polynomial 13, [28, 1, 3, 22, 5, 20, 16], ⟨479, true, (62719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [16, 20, 27, 1, 5, 2, 18], ⟨569, true, (16373/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [15, 1, 20, 23, 4, 14, 25], ⟨127, true, (168793/500000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (168793/500000)⟩, ⟨569, true, (16373/100000)⟩, ⟨479, true, (62719/500000)⟩, ⟨36, true, (69527/500000)⟩, ⟨359, true, (16911/50000)⟩, ⟨123, true, (173053/500000)⟩, ⟨79, true, (32553/100000)⟩, ⟨59, true, (349727/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 30, [30, 28, 1], ⟨59, true, (34973/100000)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (34973/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-34973/100000),[])]
def factor1 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-168793/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (34973/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((34973/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (168793/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((168793/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(232729/500000)), ((31/251),(481619/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(387167/1000000)), ((88279/250000),(161721/250000)), ((410799/1000000),(156699/200000)), ((220043/1000000),(694503/1000000)), ((702049/1000000),1), ((31/251),(64561/125000)), ((31/251),(119371/250000)), ((732679/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(119371/250000)⟩, ⟨1,8,true,(410799/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmmp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmppmmmpp
