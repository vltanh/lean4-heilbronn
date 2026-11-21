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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmm

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmpp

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

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((7940708848493/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4038472127903/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6952512208117/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5504713829611/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1335135241/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((38516555332987/3150050000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4873403/62750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11996332170389/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (485825527/1575025000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (125518499/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((125518499/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10464737193/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10464737193/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (15191399459/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((15191399459/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (14439987549887/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14439987549887/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (485825527/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-485825527/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274277944917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274277944917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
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
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (29241/15625)
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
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
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (67/125) (38/125) (29241/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (67/125) (14439987549887/50200000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (14439987549887/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14439987549887/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 62, 69, 68, 17], ⟨25, true, (26147/125000)⟩⟩, ⟨.polynomial 1, [69, 33, 67, 37, 3], ⟨37, true, (99877/1000000)⟩⟩, ⟨.polynomial 2, [52, 36, 48, 43, 12], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 3, [50, 37, 49, 40, 13], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 4, [58, 29, 48, 41, 10], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 5, [55, 30, 49, 36, 11], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 6, [46, 5, 55, 74, 59, 71, 18], ⟨57, true, (32167/250000)⟩⟩, ⟨.polynomial 7, [61, 70, 41, 6, 53, 75, 22], ⟨236, true, (71713/500000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (71713/500000)⟩, ⟨57, true, (32167/250000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨139, true, (210237/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨37, true, (99877/1000000)⟩, ⟨25, true, (26147/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 70, 31, 76, 3, 71, 23], ⟨369, true, (5743/40000)⟩⟩, ⟨.polynomial 9, [64, 70, 46, 80, 63, 72, 15], ⟨36, true, (30603/250000)⟩⟩, ⟨.polynomial 10, [61, 71, 41, 81, 60, 73, 16], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 11, [47, 59, 43, 62, 46, 60, 23], ⟨579, true, (107251/1000000)⟩⟩, ⟨.polynomial 12, [54, 57, 43, 65, 49, 61, 16], ⟨257, true, (54309/500000)⟩⟩, ⟨.polynomial 13, [86, 49, 62, 81, 83, 55, 24], ⟨47, true, (51061/500000)⟩⟩, ⟨.polynomial 14, [0, 49, 71, 56, 78, 50, 33], ⟨479, true, (101423/1000000)⟩⟩, ⟨.polynomial 15, [65, 51, 60, 57, 64, 52, 26], ⟨147, true, (178931/1000000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (178931/1000000)⟩, ⟨479, true, (101423/1000000)⟩, ⟨47, true, (51061/500000)⟩, ⟨257, true, (54309/500000)⟩, ⟨579, true, (107251/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨36, true, (30603/250000)⟩, ⟨369, true, (5743/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 50, 79, 70, 87, 53, 34], ⟨256, true, (71713/500000)⟩⟩, ⟨.polynomial 17, [6, 12, 76, 58, 81, 51, 35], ⟨469, true, (144891/1000000)⟩⟩, ⟨.polynomial 18, [81, 13, 77, 55, 80, 52, 36], ⟨569, true, (5743/40000)⟩⟩, ⟨.polynomial 19, [69, 51, 13, 72, 63, 59, 26], ⟨137, true, (49391/500000)⟩⟩, ⟨.polynomial 20, [94, 50, 88, 69, 19, 60, 31], ⟨47, true, (102739/1000000)⟩⟩, ⟨.polynomial 21, [11, 80, 12], ⟨39, true, (358987/1000000)⟩⟩, ⟨.polynomial 22, [11, 81, 4], ⟨49, true, (166537/500000)⟩⟩, ⟨.polynomial 23, [2, 81, 49], ⟨48, true, (288739/1000000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (288739/1000000)⟩, ⟨49, true, (166537/500000)⟩, ⟨39, true, (358987/1000000)⟩, ⟨47, true, (102739/1000000)⟩, ⟨137, true, (49391/500000)⟩, ⟨569, true, (5743/40000)⟩, ⟨469, true, (144891/1000000)⟩, ⟨256, true, (71713/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 83, 5], ⟨59, true, (13183/40000)⟩⟩, ⟨.polynomial 25, [78, 12, 61], ⟨235, true, (147309/500000)⟩⟩, ⟨.polynomial 26, [18, 72, 60], ⟨123, true, (164713/500000)⟩⟩, ⟨.polynomial 27, [63, 59, 15], ⟨359, true, (293251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [49, 71, 87, 99, 96, 2, 0], ⟨356, true, (338741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [49, 69, 8, 27, 4, 1, 57], ⟨579, true, (1807/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 66, 23, 28, 6, 69, 59], ⟨478, true, (14221/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 67, 24, 29, 91, 26, 56], ⟨179, true, (11021/100000)⟩⟩]
def state3 : List Endpoint := [⟨179, true, (11021/100000)⟩, ⟨478, true, (14221/125000)⟩, ⟨579, true, (1807/12500)⟩, ⟨356, true, (338741/1000000)⟩, ⟨359, true, (293251/1000000)⟩, ⟨123, true, (164713/500000)⟩, ⟨235, true, (147309/500000)⟩, ⟨59, true, (13183/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 66, 93, 22, 97, 74, 63], ⟨456, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 67, 94, 23, 10, 71, 27], ⟨469, true, (161753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [52, 68, 95, 24, 9, 6, 59], ⟨569, true, (154553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 69, 96, 25, 92, 67, 3], ⟨679, true, (122401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [52, 5, 94, 15, 110, 92, 88], ⟨237, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [52, 33, 98, 100, 111, 11, 10], ⟨236, true, (6189/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [53, 34, 99, 101, 111, 89, 88], ⟨246, true, (45299/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [52, 4, 98, 102, 107, 17], ⟨36, true, (125221/1000000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (125221/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨236, true, (6189/40000)⟩, ⟨237, true, (28993/250000)⟩, ⟨679, true, (122401/1000000)⟩, ⟨569, true, (154553/1000000)⟩, ⟨469, true, (161753/1000000)⟩, ⟨456, true, (130659/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨36, true, (125221/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨236, true, (6189/40000)⟩, ⟨237, true, (28993/250000)⟩, ⟨679, true, (122401/1000000)⟩, ⟨569, true, (154553/1000000)⟩, ⟨469, true, (161753/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨579, true, (1807/12500)⟩, ⟨356, true, (338741/1000000)⟩, ⟨123, true, (164713/500000)⟩, ⟨137, true, (49391/500000)⟩, ⟨256, true, (71713/500000)⟩, ⟨147, true, (178931/1000000)⟩, ⟨479, true, (101423/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨139, true, (210237/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨25, true, (26147/125000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 20, 23, 24, 25, 29, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 82, 83, 84, 86, 89, 90, 92, 96, 99, 100, 101, 103, 105, 107, 108, 109, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [32, 5, 63, 66, 37, 22], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [33, 6, 64, 67, 34, 21], ⟨568, false, (727131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [33, 56, 61, 5, 73, 2, 17], ⟨67, true, (97923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [34, 57, 62, 6, 15, 12, 10], ⟨567, true, (161779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [35, 58, 63, 7, 61, 21, 20], ⟨179, true, (5729/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [34, 55, 63, 7, 36, 29], ⟨346, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [34, 24, 64, 7, 33, 27], ⟨468, false, (656907/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [32, 48, 63, 65, 10, 18, 55], ⟨367, true, (98347/1000000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (98347/1000000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨179, true, (5729/40000)⟩, ⟨567, true, (161779/1000000)⟩, ⟨67, true, (97923/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [33, 49, 64, 66, 67, 21, 22], ⟨467, true, (110547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [32, 23, 57, 63, 19, 69, 66], ⟨127, true, (157763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 24, 58, 64, 60, 28, 51], ⟨167, true, (49851/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 7, 3, 62, 64, 57, 55], ⟨478, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [34, 20, 60, 63, 86, 31, 82], ⟨27, true, (130321/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 53, 1, 4, 75, 15, 74], ⟨237, true, (3257/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [12, 54, 56, 10, 83, 14, 82], ⟨37, true, (152971/1000000)⟩⟩, ⟨.polynomial 28, [25, 40], ⟨239, true, (120699/500000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (120699/500000)⟩, ⟨37, true, (152971/1000000)⟩, ⟨237, true, (3257/25000)⟩, ⟨27, true, (130321/1000000)⟩, ⟨478, true, (29129/250000)⟩, ⟨167, true, (49851/500000)⟩, ⟨127, true, (157763/500000)⟩, ⟨467, true, (110547/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [31, 79, 22], ⟨49, true, (21871/62500)⟩⟩, ⟨.polynomial 30, [83, 80, 22], ⟨59, true, (340553/1000000)⟩⟩, ⟨.polynomial 31, [15, 81, 22], ⟨79, true, (78331/250000)⟩⟩, ⟨.polynomial 32, [5, 78, 73], ⟨234, true, (7907/25000)⟩⟩, ⟨.polynomial 33, [22, 78, 70], ⟨123, true, (13629/40000)⟩⟩, ⟨.polynomial 34, [72, 13, 17], ⟨356, true, (176563/500000)⟩⟩, ⟨.polynomial 35, [73, 70, 30], ⟨359, true, (1033/3125)⟩⟩, ⟨.polynomial 36, [14, 11, 63], ⟨468, true, (320063/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (320063/1000000)⟩, ⟨359, true, (1033/3125)⟩, ⟨356, true, (176563/500000)⟩, ⟨123, true, (13629/40000)⟩, ⟨234, true, (7907/25000)⟩, ⟨79, true, (78331/250000)⟩, ⟨59, true, (340553/1000000)⟩, ⟨49, true, (21871/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [98, 6, 94, 93, 59], ⟨25, true, (54017/250000)⟩⟩, ⟨.polynomial 4, [4, 68, 82, 77, 51], ⟨139, true, (217183/1000000)⟩⟩, ⟨.polynomial 37, [78, 89, 76, 8, 4, 90, 61], ⟨156, true, (34247/250000)⟩⟩, ⟨.polynomial 38, [96, 85, 5, 99, 93, 6, 53], ⟨36, true, (68851/500000)⟩⟩, ⟨.polynomial 39, [95, 86, 35, 100, 94, 88, 54], ⟨46, true, (12007/125000)⟩⟩, ⟨.polynomial 12, [84, 19, 76, 15, 81, 88, 53], ⟨257, true, (59509/500000)⟩⟩, ⟨.polynomial 13, [103, 81, 89, 99, 17, 85, 60], ⟨47, true, (108243/1000000)⟩⟩, ⟨.polynomial 14, [0, 8, 12, 86, 14, 82, 68], ⟨479, true, (61051/500000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (61051/500000)⟩, ⟨47, true, (108243/1000000)⟩, ⟨257, true, (59509/500000)⟩, ⟨46, true, (12007/125000)⟩, ⟨36, true, (68851/500000)⟩, ⟨156, true, (34247/250000)⟩, ⟨139, true, (217183/1000000)⟩, ⟨25, true, (54017/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (61051/500000)⟩, ⟨47, true, (108243/1000000)⟩, ⟨257, true, (59509/500000)⟩, ⟨46, true, (12007/125000)⟩, ⟨36, true, (68851/500000)⟩, ⟨156, true, (34247/250000)⟩, ⟨139, true, (217183/1000000)⟩, ⟨25, true, (54017/250000)⟩, ⟨468, true, (320063/1000000)⟩, ⟨359, true, (1033/3125)⟩, ⟨356, true, (176563/500000)⟩, ⟨123, true, (13629/40000)⟩, ⟨234, true, (7907/25000)⟩, ⟨79, true, (78331/250000)⟩, ⟨59, true, (340553/1000000)⟩, ⟨239, true, (120699/500000)⟩, ⟨37, true, (152971/1000000)⟩, ⟨237, true, (3257/25000)⟩, ⟨27, true, (130321/1000000)⟩, ⟨167, true, (49851/500000)⟩, ⟨127, true, (157763/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨179, true, (5729/40000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨569, true, (154553/1000000)⟩, ⟨469, true, (161753/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 26, 27, 30, 31, 33, 37, 38, 39, 48, 54, 56, 57, 58, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [62, 53, 20, 57, 61, 54, 35], ⟨147, true, (92461/500000)⟩⟩, ⟨.polynomial 40, [75, 28, 16, 68, 71, 11, 39], ⟨256, true, (40741/250000)⟩⟩, ⟨.polynomial 22, [5, 66, 30], ⟨49, true, (350809/1000000)⟩⟩, ⟨.polynomial 25, [20, 5, 56], ⟨235, true, (171149/500000)⟩⟩, ⟨.polynomial 41, [60, 54, 4], ⟨349, true, (154051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 63, 69, 76, 74, 1, 14], ⟨356, true, (370897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [48, 64, 70, 77, 22, 23, 56], ⟨367, true, (27901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [48, 63, 8, 23, 21, 16, 54], ⟨579, true, (76011/500000)⟩⟩]
def state9 : List Endpoint := [⟨579, true, (76011/500000)⟩, ⟨367, true, (27901/250000)⟩, ⟨356, true, (370897/1000000)⟩, ⟨349, true, (154051/500000)⟩, ⟨235, true, (171149/500000)⟩, ⟨49, true, (350809/1000000)⟩, ⟨256, true, (40741/250000)⟩, ⟨147, true, (92461/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 60, 74, 12, 5, 3, 38], ⟨469, true, (83567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 61, 75, 13, 23, 18, 55], ⟨569, true, (161357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 62, 76, 14, 23, 60, 33], ⟨679, true, (5381/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 16, 77, 78, 85, 7, 22], ⟨236, true, (40759/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 17, 78, 79, 30, 14, 32], ⟨267, true, (74527/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 69, 74, 30, 11, 7, 42], ⟨567, true, (169063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [50, 70, 75, 31, 73, 20, 44], ⟨179, true, (144203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 68, 17, 32, 86, 19, 82], ⟨67, true, (20013/200000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (20013/200000)⟩, ⟨179, true, (144203/1000000)⟩, ⟨567, true, (169063/1000000)⟩, ⟨267, true, (74527/500000)⟩, ⟨236, true, (40759/250000)⟩, ⟨679, true, (5381/40000)⟩, ⟨569, true, (161357/1000000)⟩, ⟨469, true, (83567/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [49, 60, 74, 76, 77, 15, 16], ⟨467, true, (115507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [42, 3, 10, 70, 72, 65, 25], ⟨478, true, (121707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [49, 10, 68, 71, 92, 25, 88], ⟨27, true, (32793/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [40, 62, 1, 2, 31, 7, 82], ⟨237, true, (68793/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 63, 65, 6, 89, 24, 88], ⟨37, true, (154567/1000000)⟩⟩, ⟨.polynomial 28, [32, 54], ⟨239, true, (249677/1000000)⟩⟩, ⟨.polynomial 29, [25, 86, 13], ⟨49, true, (35619/100000)⟩⟩, ⟨.polynomial 30, [90, 87, 13], ⟨59, true, (347357/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (347357/1000000)⟩, ⟨49, true, (35619/100000)⟩, ⟨239, true, (249677/1000000)⟩, ⟨37, true, (154567/1000000)⟩, ⟨237, true, (68793/500000)⟩, ⟨27, true, (32793/250000)⟩, ⟨478, true, (121707/1000000)⟩, ⟨467, true, (115507/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [8, 88, 13], ⟨79, true, (32759/100000)⟩⟩, ⟨.polynomial 32, [5, 86, 81], ⟨234, true, (161793/500000)⟩⟩, ⟨.polynomial 33, [14, 86, 78], ⟨123, true, (87259/250000)⟩⟩, ⟨.polynomial 42, [87, 14, 46], ⟨127, true, (85439/250000)⟩⟩, ⟨.polynomial 34, [81, 21, 14], ⟨356, true, (373667/1000000)⟩⟩, ⟨.polynomial 35, [82, 79, 21], ⟨359, true, (169011/500000)⟩⟩, ⟨.polynomial 36, [13, 12, 73], ⟨468, true, (165107/500000)⟩⟩, ⟨.polynomial 0, [105, 7, 101, 100, 69], ⟨25, true, (21683/100000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (21683/100000)⟩, ⟨468, true, (165107/500000)⟩, ⟨359, true, (169011/500000)⟩, ⟨356, true, (373667/1000000)⟩, ⟨127, true, (85439/250000)⟩, ⟨123, true, (87259/250000)⟩, ⟨234, true, (161793/500000)⟩, ⟨79, true, (32759/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨25, true, (21683/100000)⟩, ⟨468, true, (165107/500000)⟩, ⟨359, true, (169011/500000)⟩, ⟨356, true, (373667/1000000)⟩, ⟨127, true, (85439/250000)⟩, ⟨123, true, (87259/250000)⟩, ⟨234, true, (161793/500000)⟩, ⟨79, true, (32759/100000)⟩, ⟨59, true, (347357/1000000)⟩, ⟨49, true, (35619/100000)⟩, ⟨239, true, (249677/1000000)⟩, ⟨37, true, (154567/1000000)⟩, ⟨237, true, (68793/500000)⟩, ⟨27, true, (32793/250000)⟩, ⟨179, true, (144203/1000000)⟩, ⟨569, true, (161357/1000000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 22, 35, 51, 53, 54, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [5, 40, 53, 48, 28], ⟨139, true, (218119/1000000)⟩⟩, ⟨.polynomial 37, [49, 59, 47, 9, 4, 60, 33], ⟨156, true, (2801/20000)⟩⟩, ⟨.polynomial 38, [65, 56, 5, 68, 63, 7, 30], ⟨36, true, (140949/1000000)⟩⟩, ⟨.polynomial 12, [54, 7, 46, 15, 51, 58, 29], ⟨257, true, (3867/31250)⟩⟩, ⟨.polynomial 13, [71, 51, 59, 67, 17, 55, 33], ⟨47, true, (108383/1000000)⟩⟩, ⟨.polynomial 14, [0, 7, 12, 56, 14, 52, 39], ⟨479, true, (125751/1000000)⟩⟩, ⟨.polynomial 15, [62, 53, 10, 57, 61, 54, 35], ⟨147, true, (23653/125000)⟩⟩, ⟨.polynomial 40, [75, 22, 17, 68, 71, 10, 39], ⟨256, true, (171553/1000000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (171553/1000000)⟩, ⟨147, true, (23653/125000)⟩, ⟨479, true, (125751/1000000)⟩, ⟨47, true, (108383/1000000)⟩, ⟨257, true, (3867/31250)⟩, ⟨36, true, (140949/1000000)⟩, ⟨156, true, (2801/20000)⟩, ⟨139, true, (218119/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [20, 4, 55], ⟨235, true, (35433/100000)⟩⟩, ⟨.polynomial 41, [59, 53, 3], ⟨349, true, (311751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 62, 68, 75, 73, 1, 12], ⟨356, true, (188903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [47, 63, 69, 76, 22, 23, 55], ⟨367, true, (28327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 62, 7, 23, 20, 14, 53], ⟨579, true, (9613/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [46, 59, 73, 10, 22, 3, 37], ⟨469, true, (84203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 60, 74, 11, 22, 16, 54], ⟨569, true, (20421/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 61, 75, 12, 22, 59, 29], ⟨679, true, (136991/1000000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (136991/1000000)⟩, ⟨569, true, (20421/125000)⟩, ⟨469, true, (84203/500000)⟩, ⟨579, true, (9613/62500)⟩, ⟨367, true, (28327/250000)⟩, ⟨356, true, (188903/500000)⟩, ⟨349, true, (311751/1000000)⟩, ⟨235, true, (35433/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 14, 76, 77, 84, 7, 21], ⟨236, true, (82951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 15, 77, 78, 30, 13, 21], ⟨267, true, (3901/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [48, 68, 73, 30, 10, 7, 41], ⟨567, true, (171247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [49, 69, 74, 31, 72, 18, 43], ⟨179, true, (28867/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 67, 16, 32, 85, 17, 81], ⟨67, true, (100879/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [48, 59, 73, 75, 76, 14, 15], ⟨467, true, (23397/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 3, 10, 69, 71, 64, 23], ⟨478, true, (122991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [48, 10, 67, 70, 91, 23, 87], ⟨27, true, (65633/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (65633/500000)⟩, ⟨478, true, (122991/1000000)⟩, ⟨467, true, (23397/200000)⟩, ⟨67, true, (100879/1000000)⟩, ⟨179, true, (28867/200000)⟩, ⟨567, true, (171247/1000000)⟩, ⟨267, true, (3901/25000)⟩, ⟨236, true, (82951/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [42, 61, 1, 2, 30, 7, 81], ⟨237, true, (139293/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [45, 62, 64, 6, 88, 22, 87], ⟨37, true, (77491/500000)⟩⟩, ⟨.polynomial 28, [31, 53], ⟨239, true, (31971/125000)⟩⟩, ⟨.polynomial 29, [43, 85, 13], ⟨49, true, (178731/500000)⟩⟩, ⟨.polynomial 30, [89, 86, 13], ⟨59, true, (43671/125000)⟩⟩, ⟨.polynomial 31, [8, 87, 13], ⟨79, true, (33087/100000)⟩⟩, ⟨.polynomial 32, [5, 85, 80], ⟨234, true, (325293/1000000)⟩⟩, ⟨.polynomial 33, [14, 85, 77], ⟨123, true, (175951/500000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (175951/500000)⟩, ⟨234, true, (325293/1000000)⟩, ⟨79, true, (33087/100000)⟩, ⟨59, true, (43671/125000)⟩, ⟨49, true, (178731/500000)⟩, ⟨239, true, (31971/125000)⟩, ⟨37, true, (77491/500000)⟩, ⟨237, true, (139293/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨123, true, (175951/500000)⟩, ⟨234, true, (325293/1000000)⟩, ⟨79, true, (33087/100000)⟩, ⟨59, true, (43671/125000)⟩, ⟨49, true, (178731/500000)⟩, ⟨239, true, (31971/125000)⟩, ⟨37, true, (77491/500000)⟩, ⟨237, true, (139293/1000000)⟩, ⟨27, true, (65633/500000)⟩, ⟨478, true, (122991/1000000)⟩, ⟨467, true, (23397/200000)⟩, ⟨179, true, (28867/200000)⟩, ⟨267, true, (3901/25000)⟩, ⟨569, true, (20421/125000)⟩, ⟨579, true, (9613/62500)⟩, ⟨356, true, (188903/500000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 21, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [54, 12, 17], ⟨127, true, (174371/500000)⟩⟩, ⟨.polynomial 35, [48, 45, 15], ⟨359, true, (10619/31250)⟩⟩, ⟨.polynomial 36, [12, 11, 39], ⟨468, true, (20811/62500)⟩⟩, ⟨.polynomial 0, [71, 6, 67, 66, 35], ⟨25, true, (43411/200000)⟩⟩, ⟨.polynomial 4, [4, 44, 57, 52, 32], ⟨139, true, (218441/1000000)⟩⟩, ⟨.polynomial 37, [53, 63, 51, 8, 20, 64, 37], ⟨156, true, (70369/500000)⟩⟩, ⟨.polynomial 38, [69, 60, 21, 72, 67, 6, 34], ⟨36, true, (141737/1000000)⟩⟩, ⟨.polynomial 12, [58, 6, 50, 14, 55, 62, 33], ⟨257, true, (124969/1000000)⟩⟩]
def state17 : List Endpoint := [⟨257, true, (124969/1000000)⟩, ⟨36, true, (141737/1000000)⟩, ⟨156, true, (70369/500000)⟩, ⟨139, true, (218441/1000000)⟩, ⟨25, true, (43411/200000)⟩, ⟨468, true, (20811/62500)⟩, ⟨359, true, (10619/31250)⟩, ⟨127, true, (174371/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [75, 55, 63, 71, 16, 59, 37], ⟨47, true, (54199/500000)⟩⟩, ⟨.polynomial 14, [0, 7, 11, 60, 13, 56, 43], ⟨479, true, (5063/40000)⟩⟩, ⟨.polynomial 15, [66, 57, 9, 61, 65, 58, 39], ⟨147, true, (19037/100000)⟩⟩, ⟨.polynomial 40, [79, 24, 16, 72, 75, 26, 43], ⟨256, true, (173851/1000000)⟩⟩, ⟨.polynomial 25, [19, 4, 59], ⟨235, true, (178631/500000)⟩⟩, ⟨.polynomial 41, [63, 57, 3], ⟨349, true, (12503/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 66, 72, 79, 77, 1, 12], ⟨356, true, (379469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [51, 67, 73, 80, 21, 22, 59], ⟨367, true, (113713/1000000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (113713/1000000)⟩, ⟨356, true, (379469/1000000)⟩, ⟨349, true, (12503/40000)⟩, ⟨235, true, (178631/500000)⟩, ⟨256, true, (173851/1000000)⟩, ⟨147, true, (19037/100000)⟩, ⟨479, true, (5063/40000)⟩, ⟨47, true, (54199/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [51, 66, 7, 22, 19, 14, 57], ⟨579, true, (77137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 63, 77, 10, 21, 3, 41], ⟨469, true, (168701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 64, 78, 11, 21, 16, 58], ⟨569, true, (163903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 65, 79, 12, 21, 63, 30], ⟨679, true, (137543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 14, 80, 81, 88, 7, 20], ⟨236, true, (166719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 15, 81, 82, 29, 13, 20], ⟨267, true, (157843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 72, 77, 29, 10, 7, 45], ⟨567, true, (34361/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [53, 73, 78, 30, 76, 18, 47], ⟨179, true, (144381/1000000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (144381/1000000)⟩, ⟨567, true, (34361/200000)⟩, ⟨267, true, (157843/1000000)⟩, ⟨236, true, (166719/1000000)⟩, ⟨679, true, (137543/1000000)⟩, ⟨569, true, (163903/1000000)⟩, ⟨469, true, (168701/1000000)⟩, ⟨579, true, (77137/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 71, 16, 31, 89, 17, 85], ⟨67, true, (3159/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [52, 63, 77, 79, 80, 14, 15], ⟨467, true, (14669/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 3, 10, 73, 75, 68, 23], ⟨478, true, (6167/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [52, 10, 71, 74, 95, 23, 91], ⟨27, true, (65647/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [46, 65, 1, 2, 29, 7, 85], ⟨237, true, (139727/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 66, 68, 6, 92, 22, 91], ⟨37, true, (155083/1000000)⟩⟩, ⟨.polynomial 28, [30, 57], ⟨239, true, (64467/250000)⟩⟩, ⟨.polynomial 29, [47, 89, 13], ⟨49, true, (357757/1000000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (357757/1000000)⟩, ⟨239, true, (64467/250000)⟩, ⟨37, true, (155083/1000000)⟩, ⟨237, true, (139727/1000000)⟩, ⟨27, true, (65647/500000)⟩, ⟨478, true, (6167/50000)⟩, ⟨467, true, (14669/125000)⟩, ⟨67, true, (3159/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨49, true, (357757/1000000)⟩, ⟨239, true, (64467/250000)⟩, ⟨37, true, (155083/1000000)⟩, ⟨237, true, (139727/1000000)⟩, ⟨27, true, (65647/500000)⟩, ⟨478, true, (6167/50000)⟩, ⟨467, true, (14669/125000)⟩, ⟨67, true, (3159/31250)⟩, ⟨179, true, (144381/1000000)⟩, ⟨267, true, (157843/1000000)⟩, ⟨236, true, (166719/1000000)⟩, ⟨679, true, (137543/1000000)⟩, ⟨569, true, (163903/1000000)⟩, ⟨579, true, (77137/500000)⟩, ⟨356, true, (379469/1000000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [60, 57, 12], ⟨59, true, (349903/1000000)⟩⟩, ⟨.polynomial 31, [8, 58, 12], ⟨79, true, (331631/1000000)⟩⟩, ⟨.polynomial 32, [5, 56, 51], ⟨234, true, (325727/1000000)⟩⟩, ⟨.polynomial 33, [13, 56, 48], ⟨123, true, (352719/1000000)⟩⟩, ⟨.polynomial 42, [57, 13, 20], ⟨127, true, (70109/200000)⟩⟩, ⟨.polynomial 35, [51, 48, 18], ⟨359, true, (170137/500000)⟩⟩, ⟨.polynomial 36, [12, 11, 42], ⟨468, true, (83423/250000)⟩⟩, ⟨.polynomial 0, [74, 6, 70, 69, 38], ⟨25, true, (43423/200000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (43423/200000)⟩, ⟨468, true, (83423/250000)⟩, ⟨359, true, (170137/500000)⟩, ⟨127, true, (70109/200000)⟩, ⟨123, true, (352719/1000000)⟩, ⟨234, true, (325727/1000000)⟩, ⟨79, true, (331631/1000000)⟩, ⟨59, true, (349903/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [4, 47, 60, 55, 35], ⟨139, true, (218533/1000000)⟩⟩, ⟨.polynomial 37, [56, 66, 54, 8, 23, 67, 40], ⟨156, true, (17623/125000)⟩⟩, ⟨.polynomial 38, [72, 63, 24, 75, 70, 6, 37], ⟨36, true, (2219/15625)⟩⟩, ⟨.polynomial 12, [61, 6, 53, 14, 58, 65, 36], ⟨257, true, (31321/250000)⟩⟩, ⟨.polynomial 13, [78, 58, 66, 74, 16, 62, 40], ⟨47, true, (108403/1000000)⟩⟩, ⟨.polynomial 14, [0, 7, 11, 63, 13, 59, 46], ⟨479, true, (126773/1000000)⟩⟩, ⟨.polynomial 15, [69, 60, 9, 64, 68, 61, 42], ⟨147, true, (95333/500000)⟩⟩, ⟨.polynomial 40, [82, 27, 16, 75, 78, 29, 46], ⟨256, true, (34941/200000)⟩⟩]
def state22 : List Endpoint := [⟨256, true, (34941/200000)⟩, ⟨147, true, (95333/500000)⟩, ⟨479, true, (126773/1000000)⟩, ⟨47, true, (108403/1000000)⟩, ⟨257, true, (31321/250000)⟩, ⟨36, true, (2219/15625)⟩, ⟨156, true, (17623/125000)⟩, ⟨139, true, (218533/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [19, 4, 62], ⟨235, true, (358011/1000000)⟩⟩, ⟨.polynomial 41, [66, 60, 3], ⟨349, true, (312773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 69, 75, 82, 80, 1, 12], ⟨356, true, (3799/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 70, 76, 83, 21, 22, 62], ⟨367, true, (14227/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [54, 69, 7, 22, 19, 14, 60], ⟨579, true, (38599/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 66, 80, 10, 21, 3, 44], ⟨469, true, (168771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [54, 67, 81, 11, 21, 16, 61], ⟨569, true, (41011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 68, 82, 12, 21, 66, 31], ⟨679, true, (137681/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (137681/1000000)⟩, ⟨569, true, (41011/250000)⟩, ⟨469, true, (168771/1000000)⟩, ⟨579, true, (38599/250000)⟩, ⟨367, true, (14227/125000)⟩, ⟨356, true, (3799/10000)⟩, ⟨349, true, (312773/1000000)⟩, ⟨235, true, (358011/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [54, 14, 83, 84, 91, 7, 20], ⟨236, true, (8347/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [55, 15, 84, 85, 29, 13, 20], ⟨267, true, (158309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [55, 75, 80, 29, 10, 7, 48], ⟨567, true, (85993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [56, 76, 81, 30, 79, 18, 50], ⟨179, true, (72197/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [56, 74, 16, 31, 92, 17, 88], ⟨67, true, (20231/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [55, 66, 80, 82, 83, 14, 15], ⟨467, true, (29361/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 3, 10, 76, 78, 71, 23], ⟨478, true, (12343/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [55, 10, 74, 77, 98, 23, 94], ⟨27, true, (131301/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (131301/1000000)⟩, ⟨478, true, (12343/100000)⟩, ⟨467, true, (29361/250000)⟩, ⟨67, true, (20231/200000)⟩, ⟨179, true, (72197/500000)⟩, ⟨567, true, (85993/500000)⟩, ⟨267, true, (158309/1000000)⟩, ⟨236, true, (8347/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [49, 68, 1, 2, 29, 7, 88], ⟨237, true, (437/3125)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [52, 69, 71, 6, 95, 22, 94], ⟨37, true, (155119/1000000)⟩⟩, ⟨.polynomial 28, [30, 60], ⟨239, true, (129233/500000)⟩⟩, ⟨.polynomial 29, [50, 92, 13], ⟨49, true, (357827/1000000)⟩⟩, ⟨.polynomial 30, [96, 93, 13], ⟨59, true, (87511/250000)⟩⟩, ⟨.polynomial 31, [8, 94, 13], ⟨79, true, (82959/250000)⟩⟩, ⟨.polynomial 32, [5, 92, 87], ⟨234, true, (4073/12500)⟩⟩, ⟨.polynomial 33, [14, 92, 84], ⟨123, true, (17647/50000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (17647/50000)⟩, ⟨234, true, (4073/12500)⟩, ⟨79, true, (82959/250000)⟩, ⟨59, true, (87511/250000)⟩, ⟨49, true, (357827/1000000)⟩, ⟨239, true, (129233/500000)⟩, ⟨37, true, (155119/1000000)⟩, ⟨237, true, (437/3125)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨123, true, (17647/50000)⟩, ⟨234, true, (4073/12500)⟩, ⟨79, true, (82959/250000)⟩, ⟨59, true, (87511/250000)⟩, ⟨49, true, (357827/1000000)⟩, ⟨239, true, (129233/500000)⟩, ⟨37, true, (155119/1000000)⟩, ⟨237, true, (437/3125)⟩, ⟨27, true, (131301/1000000)⟩, ⟨478, true, (12343/100000)⟩, ⟨467, true, (29361/250000)⟩, ⟨179, true, (72197/500000)⟩, ⟨267, true, (158309/1000000)⟩, ⟨569, true, (41011/250000)⟩, ⟨579, true, (38599/250000)⟩, ⟨356, true, (3799/10000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 21, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 42, [54, 12, 17], ⟨127, true, (351011/1000000)⟩⟩, ⟨.polynomial 35, [48, 45, 15], ⟨359, true, (85099/250000)⟩⟩, ⟨.polynomial 36, [12, 11, 39], ⟨468, true, (166937/500000)⟩⟩, ⟨.polynomial 0, [71, 6, 67, 66, 35], ⟨25, true, (217131/1000000)⟩⟩, ⟨.polynomial 4, [4, 44, 57, 52, 32], ⟨139, true, (109279/500000)⟩⟩, ⟨.polynomial 37, [53, 63, 51, 8, 20, 64, 37], ⟨156, true, (17631/125000)⟩⟩, ⟨.polynomial 38, [69, 60, 21, 72, 67, 6, 34], ⟨36, true, (14209/100000)⟩⟩, ⟨.polynomial 12, [58, 6, 50, 14, 55, 62, 33], ⟨257, true, (25073/200000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (25073/200000)⟩, ⟨36, true, (14209/100000)⟩, ⟨156, true, (17631/125000)⟩, ⟨139, true, (109279/500000)⟩, ⟨25, true, (217131/1000000)⟩, ⟨468, true, (166937/500000)⟩, ⟨359, true, (85099/250000)⟩, ⟨127, true, (351011/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [75, 55, 63, 71, 16, 59, 37], ⟨47, true, (27101/250000)⟩⟩, ⟨.polynomial 14, [0, 7, 11, 60, 13, 56, 43], ⟨479, true, (5073/40000)⟩⟩, ⟨.polynomial 15, [66, 57, 9, 61, 65, 58, 39], ⟨147, true, (95371/500000)⟩⟩, ⟨.polynomial 40, [79, 24, 16, 72, 75, 26, 43], ⟨256, true, (43733/250000)⟩⟩, ⟨.polynomial 25, [19, 4, 59], ⟨235, true, (71641/200000)⟩⟩, ⟨.polynomial 41, [63, 57, 3], ⟨349, true, (12513/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 66, 72, 79, 77, 1, 12], ⟨356, true, (380013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [51, 67, 73, 80, 21, 22, 59], ⟨367, true, (28461/250000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (28461/250000)⟩, ⟨356, true, (380013/1000000)⟩, ⟨349, true, (12513/40000)⟩, ⟨235, true, (71641/200000)⟩, ⟨256, true, (43733/250000)⟩, ⟨147, true, (95371/500000)⟩, ⟨479, true, (5073/40000)⟩, ⟨47, true, (27101/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [51, 66, 7, 22, 19, 14, 57], ⟨579, true, (154429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 63, 77, 10, 21, 3, 41], ⟨469, true, (42197/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 64, 78, 11, 21, 16, 58], ⟨569, true, (164081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 65, 79, 12, 21, 63, 30], ⟨679, true, (137719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 14, 80, 81, 88, 7, 20], ⟨236, true, (83499/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 15, 81, 82, 29, 13, 20], ⟨267, true, (158429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 72, 77, 29, 10, 7, 45], ⟨567, true, (86017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [53, 73, 78, 30, 76, 18, 47], ⟨179, true, (144397/1000000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (144397/1000000)⟩, ⟨567, true, (86017/500000)⟩, ⟨267, true, (158429/1000000)⟩, ⟨236, true, (83499/500000)⟩, ⟨679, true, (137719/1000000)⟩, ⟨569, true, (164081/1000000)⟩, ⟨469, true, (42197/250000)⟩, ⟨579, true, (154429/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 71, 16, 31, 89, 17, 85], ⟨67, true, (25293/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [52, 63, 77, 79, 80, 14, 15], ⟨467, true, (117467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 3, 10, 73, 75, 68, 23], ⟨478, true, (123453/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [52, 10, 71, 74, 95, 23, 91], ⟨27, true, (131303/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [46, 65, 1, 2, 29, 7, 85], ⟨237, true, (13987/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 66, 68, 6, 92, 22, 91], ⟨37, true, (19391/125000)⟩⟩, ⟨.polynomial 28, [30, 57], ⟨239, true, (64657/250000)⟩⟩, ⟨.polynomial 29, [47, 89, 13], ⟨49, true, (89461/250000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (89461/250000)⟩, ⟨239, true, (64657/250000)⟩, ⟨37, true, (19391/125000)⟩, ⟨237, true, (13987/100000)⟩, ⟨27, true, (131303/1000000)⟩, ⟨478, true, (123453/1000000)⟩, ⟨467, true, (117467/1000000)⟩, ⟨67, true, (25293/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨49, true, (89461/250000)⟩, ⟨239, true, (64657/250000)⟩, ⟨37, true, (19391/125000)⟩, ⟨237, true, (13987/100000)⟩, ⟨27, true, (131303/1000000)⟩, ⟨478, true, (123453/1000000)⟩, ⟨467, true, (117467/1000000)⟩, ⟨67, true, (25293/250000)⟩, ⟨179, true, (144397/1000000)⟩, ⟨267, true, (158429/1000000)⟩, ⟨236, true, (83499/500000)⟩, ⟨679, true, (137719/1000000)⟩, ⟨569, true, (164081/1000000)⟩, ⟨579, true, (154429/1000000)⟩, ⟨356, true, (380013/1000000)⟩, ⟨47, true, (27101/250000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 23, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [61, 58, 12], ⟨59, true, (350081/1000000)⟩⟩, ⟨.polynomial 31, [8, 59, 12], ⟨79, true, (331891/1000000)⟩⟩, ⟨.polynomial 32, [5, 57, 52], ⟨234, true, (32587/100000)⟩⟩, ⟨.polynomial 33, [13, 57, 49], ⟨123, true, (176499/500000)⟩⟩, ⟨.polynomial 42, [58, 13, 21], ⟨127, true, (351131/1000000)⟩⟩, ⟨.polynomial 35, [52, 49, 18], ⟨359, true, (340429/1000000)⟩⟩, ⟨.polynomial 36, [12, 11, 43], ⟨468, true, (2087/6250)⟩⟩, ⟨.polynomial 0, [74, 6, 71, 70, 39], ⟨25, true, (43427/200000)⟩⟩]
def state30 : List Endpoint := [⟨25, true, (43427/200000)⟩, ⟨468, true, (2087/6250)⟩, ⟨359, true, (340429/1000000)⟩, ⟨127, true, (351131/1000000)⟩, ⟨123, true, (176499/500000)⟩, ⟨234, true, (32587/100000)⟩, ⟨79, true, (331891/1000000)⟩, ⟨59, true, (350081/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [4, 48, 61, 56, 36], ⟨139, true, (43713/200000)⟩⟩, ⟨.polynomial 37, [57, 67, 55, 8, 23, 68, 41], ⟨156, true, (28213/200000)⟩⟩, ⟨.polynomial 38, [73, 64, 24, 76, 71, 6, 38], ⟨36, true, (142109/1000000)⟩⟩, ⟨.polynomial 12, [62, 6, 54, 14, 59, 66, 37], ⟨257, true, (125387/1000000)⟩⟩, ⟨.polynomial 14, [27, 6, 10, 63, 12, 59, 46], ⟨479, true, (126839/1000000)⟩⟩, ⟨.polynomial 15, [69, 60, 8, 64, 68, 61, 42], ⟨147, true, (95381/500000)⟩⟩, ⟨.polynomial 40, [81, 26, 15, 75, 78, 28, 46], ⟨256, true, (174993/1000000)⟩⟩, ⟨.polynomial 25, [18, 3, 62], ⟨235, true, (358257/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (358257/1000000)⟩, ⟨256, true, (174993/1000000)⟩, ⟨147, true, (95381/500000)⟩, ⟨479, true, (126839/1000000)⟩, ⟨257, true, (125387/1000000)⟩, ⟨36, true, (142109/1000000)⟩, ⟨156, true, (28213/200000)⟩, ⟨139, true, (43713/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [66, 60, 3], ⟨349, true, (312839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 69, 75, 82, 80, 1, 11], ⟨356, true, (380043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 70, 76, 83, 20, 21, 62], ⟨367, true, (28463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [54, 69, 34, 21, 18, 13, 60], ⟨579, true, (154437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 66, 80, 9, 20, 3, 44], ⟨469, true, (21099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [54, 67, 81, 10, 20, 15, 61], ⟨569, true, (164091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 68, 82, 11, 20, 66, 30], ⟨679, true, (137729/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [54, 13, 83, 84, 90, 7, 19], ⟨236, true, (83507/500000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (83507/500000)⟩, ⟨679, true, (137729/1000000)⟩, ⟨569, true, (164091/1000000)⟩, ⟨469, true, (21099/125000)⟩, ⟨579, true, (154437/1000000)⟩, ⟨367, true, (28463/250000)⟩, ⟨356, true, (380043/1000000)⟩, ⟨349, true, (312839/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [55, 14, 84, 85, 28, 12, 19], ⟨267, true, (158461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [55, 75, 80, 28, 10, 7, 48], ⟨567, true, (172047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [56, 76, 81, 29, 79, 17, 50], ⟨179, true, (72199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [56, 74, 15, 30, 92, 16, 88], ⟨67, true, (101177/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [55, 66, 80, 82, 83, 14, 15], ⟨467, true, (58737/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 3, 10, 76, 78, 71, 22], ⟨478, true, (123459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [55, 10, 74, 77, 97, 22, 94], ⟨27, true, (16413/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [49, 68, 1, 2, 28, 7, 88], ⟨237, true, (69939/500000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (69939/500000)⟩, ⟨27, true, (16413/125000)⟩, ⟨478, true, (123459/1000000)⟩, ⟨467, true, (58737/500000)⟩, ⟨67, true, (101177/1000000)⟩, ⟨179, true, (72199/500000)⟩, ⟨567, true, (172047/1000000)⟩, ⟨267, true, (158461/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨237, true, (69939/500000)⟩, ⟨27, true, (16413/125000)⟩, ⟨478, true, (123459/1000000)⟩, ⟨467, true, (58737/500000)⟩, ⟨67, true, (101177/1000000)⟩, ⟨179, true, (72199/500000)⟩, ⟨567, true, (172047/1000000)⟩, ⟨267, true, (158461/1000000)⟩, ⟨236, true, (83507/500000)⟩, ⟨679, true, (137729/1000000)⟩, ⟨569, true, (164091/1000000)⟩, ⟨469, true, (21099/125000)⟩, ⟨579, true, (154437/1000000)⟩, ⟨356, true, (380043/1000000)⟩, ⟨36, true, (142109/1000000)⟩, ⟨123, true, (176499/500000)⟩, ⟨47, true, (27101/250000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 21, 28, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [21, 37, 39, 6, 63, 14, 62], ⟨37, true, (155131/1000000)⟩⟩, ⟨.polynomial 28, [16, 28], ⟨239, true, (258671/1000000)⟩⟩, ⟨.polynomial 29, [19, 60, 13], ⟨49, true, (44731/125000)⟩⟩, ⟨.polynomial 30, [64, 61, 13], ⟨59, true, (350091/1000000)⟩⟩, ⟨.polynomial 31, [8, 62, 13], ⟨79, true, (165953/500000)⟩⟩, ⟨.polynomial 32, [5, 60, 55], ⟨234, true, (162939/500000)⟩⟩, ⟨.polynomial 33, [14, 60, 52], ⟨123, true, (176507/500000)⟩⟩, ⟨.polynomial 42, [61, 14, 25], ⟨127, true, (351163/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (351163/1000000)⟩, ⟨123, true, (176507/500000)⟩, ⟨234, true, (162939/500000)⟩, ⟨79, true, (165953/500000)⟩, ⟨59, true, (350091/1000000)⟩, ⟨49, true, (44731/125000)⟩, ⟨239, true, (258671/1000000)⟩, ⟨37, true, (155131/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [55, 52, 20], ⟨359, true, (340437/1000000)⟩⟩, ⟨.polynomial 36, [12, 11, 46], ⟨468, true, (333933/1000000)⟩⟩, ⟨.polynomial 37, [58, 68, 56, 6, 23, 69, 42], ⟨156, true, (14107/100000)⟩⟩, ⟨.polynomial 38, [74, 65, 24, 77, 72, 4, 39], ⟨36, true, (71057/500000)⟩⟩, ⟨.polynomial 12, [63, 4, 55, 12, 60, 67, 38], ⟨257, true, (7837/62500)⟩⟩, ⟨.polynomial 14, [29, 4, 8, 64, 10, 60, 47], ⟨479, true, (63421/500000)⟩⟩, ⟨.polynomial 15, [70, 61, 6, 65, 69, 62, 43], ⟨147, true, (190767/1000000)⟩⟩, ⟨.polynomial 40, [82, 25, 13, 76, 79, 28, 47], ⟨256, true, (175009/1000000)⟩⟩]
def state35 : List Endpoint := [⟨256, true, (175009/1000000)⟩, ⟨147, true, (190767/1000000)⟩, ⟨479, true, (63421/500000)⟩, ⟨257, true, (7837/62500)⟩, ⟨36, true, (71057/500000)⟩, ⟨156, true, (14107/100000)⟩, ⟨468, true, (333933/1000000)⟩, ⟨359, true, (340437/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 43, [79, 53, 77, 61, 4, 55, 38], ⟨78, true, (24173/250000)⟩⟩, ⟨.polynomial 25, [17, 4, 64], ⟨235, true, (35827/100000)⟩⟩, ⟨.polynomial 41, [68, 62, 4], ⟨349, true, (156421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 71, 77, 84, 82, 1, 10], ⟨356, true, (7601/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 72, 78, 85, 19, 20, 64], ⟨367, true, (56927/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [56, 71, 37, 20, 17, 12, 62], ⟨579, true, (154439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [55, 68, 82, 10, 19, 3, 47], ⟨469, true, (168793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [56, 69, 83, 11, 19, 14, 63], ⟨569, true, (164093/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (164093/1000000)⟩, ⟨469, true, (168793/1000000)⟩, ⟨579, true, (154439/1000000)⟩, ⟨367, true, (56927/500000)⟩, ⟨356, true, (7601/20000)⟩, ⟨349, true, (156421/500000)⟩, ⟨235, true, (35827/100000)⟩, ⟨78, true, (24173/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 70, 84, 12, 19, 68, 29], ⟨679, true, (137731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [56, 14, 85, 86, 92, 7, 18], ⟨236, true, (83509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [57, 15, 86, 87, 27, 13, 18], ⟨267, true, (158469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 77, 82, 27, 11, 7, 51], ⟨567, true, (3441/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [57, 75, 15, 28, 93, 16, 89], ⟨67, true, (50589/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [56, 67, 81, 83, 84, 14, 15], ⟨467, true, (4699/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [52, 2, 9, 77, 79, 72, 20], ⟨478, true, (123461/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [50, 68, 0, 1, 25, 5, 88], ⟨237, true, (3497/25000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (3497/25000)⟩, ⟨478, true, (123461/1000000)⟩, ⟨467, true, (4699/40000)⟩, ⟨67, true, (50589/500000)⟩, ⟨567, true, (3441/20000)⟩, ⟨267, true, (158469/1000000)⟩, ⟨236, true, (83509/500000)⟩, ⟨679, true, (137731/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨237, true, (3497/25000)⟩, ⟨478, true, (123461/1000000)⟩, ⟨67, true, (50589/500000)⟩, ⟨267, true, (158469/1000000)⟩, ⟨236, true, (83509/500000)⟩, ⟨679, true, (137731/1000000)⟩, ⟨569, true, (164093/1000000)⟩, ⟨469, true, (168793/1000000)⟩, ⟨579, true, (154439/1000000)⟩, ⟨356, true, (7601/20000)⟩, ⟨78, true, (24173/250000)⟩, ⟨27, true, (16413/125000)⟩, ⟨47, true, (27101/250000)⟩, ⟨46, true, (12007/125000)⟩, ⟨167, true, (49851/500000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 15, 33, 48, 49, 50, 52, 55, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [13, 43, 7], ⟨49, true, (357849/1000000)⟩⟩, ⟨.polynomial 30, [47, 44, 7], ⟨59, true, (350093/1000000)⟩⟩, ⟨.polynomial 31, [4, 45, 7], ⟨79, true, (331909/1000000)⟩⟩, ⟨.polynomial 32, [3, 43, 38], ⟨234, true, (8147/25000)⟩⟩, ⟨.polynomial 33, [8, 43, 35], ⟨123, true, (176509/500000)⟩⟩, ⟨.polynomial 42, [44, 8, 19], ⟨127, true, (351171/1000000)⟩⟩, ⟨.polynomial 35, [38, 35, 14], ⟨359, true, (340439/1000000)⟩⟩, ⟨.polynomial 37, [40, 50, 38, 5, 16, 51, 29], ⟨156, true, (141071/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (141071/1000000)⟩, ⟨359, true, (340439/1000000)⟩, ⟨127, true, (351171/1000000)⟩, ⟨123, true, (176509/500000)⟩, ⟨234, true, (8147/25000)⟩, ⟨79, true, (331909/1000000)⟩, ⟨59, true, (350093/1000000)⟩, ⟨49, true, (357849/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [55, 47, 17, 56, 54, 3, 27], ⟨36, true, (28423/200000)⟩⟩, ⟨.polynomial 12, [45, 3, 37, 9, 42, 49, 26], ⟨257, true, (62697/500000)⟩⟩, ⟨.polynomial 14, [22, 3, 7, 46, 9, 42, 34], ⟨479, true, (126843/1000000)⟩⟩, ⟨.polynomial 15, [52, 43, 5, 47, 51, 44, 31], ⟨147, true, (190769/1000000)⟩⟩, ⟨.polynomial 44, [8, 37, 28, 42, 16, 13, 27], ⟨278, true, (24911/250000)⟩⟩, ⟨.polynomial 45, [53, 0, 14], ⟨248, true, (63221/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [37, 45, 59, 5, 12, 7, 41], ⟨569, true, (82047/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [36, 7, 60, 61, 26, 5, 9], ⟨267, true, (158471/1000000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (158471/1000000)⟩, ⟨569, true, (82047/500000)⟩, ⟨248, true, (63221/200000)⟩, ⟨278, true, (24911/250000)⟩, ⟨147, true, (190769/1000000)⟩, ⟨479, true, (126843/1000000)⟩, ⟨257, true, (62697/500000)⟩, ⟨36, true, (28423/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨267, true, (158471/1000000)⟩, ⟨569, true, (82047/500000)⟩, ⟨248, true, (63221/200000)⟩, ⟨147, true, (190769/1000000)⟩, ⟨479, true, (126843/1000000)⟩, ⟨237, true, (3497/25000)⟩, ⟨478, true, (123461/1000000)⟩, ⟨78, true, (24173/250000)⟩, ⟨167, true, (49851/500000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 5, 16, 17, 26, 30, 34, 41, 42, 43, 47, 48, 50, 53, 54, 55, 56, 58, 59, 61, 62, 64, 65] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [9, 11, 16, 18, 19, 3, 4], ⟨467, true, (29369/250000)⟩⟩, ⟨.polynomial 30, [24, 22, 2], ⟨59, true, (175047/500000)⟩⟩, ⟨.polynomial 42, [20, 2, 10], ⟨127, true, (351173/1000000)⟩⟩, ⟨.polynomial 36, [2, 9, 13], ⟨468, true, (333937/1000000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (333937/1000000)⟩, ⟨127, true, (351173/1000000)⟩, ⟨59, true, (175047/500000)⟩, ⟨467, true, (29369/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-175047/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-63221/200000),[])]
def factor2 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-333937/1000000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-3497/25000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-123461/1000000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-24173/250000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-351173/1000000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (175047/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((175047/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (63221/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((63221/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨468, true, (333937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((333937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (3497/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((3497/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (123461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((123461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (24173/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((24173/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (351173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((351173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123597/1000000),(463191/1000000)), ((61889/500000),(93861/200000)), ((532181/1000000),(876221/1000000)), ((105977/200000),(874887/1000000)), ((532181/1000000),(876221/1000000)), ((565747/1000000),(874887/1000000)), ((61889/500000),(1191/3125)), ((176769/500000),(16129/25000)), ((7042/15625),(783221/1000000)), ((220289/1000000),(110473/200000)), ((703847/1000000),1), ((123597/1000000),(98763/200000)), ((66447/500000),(95351/200000)), ((737727/1000000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(437551/500000)), ((15467/125000),(416543/1000000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(495503/1000000)), ((8243/62500),(477069/1000000)), ((184209/250000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(477069/1000000)⟩, ⟨1,11,false,(515847/1000000)⟩, ⟨2,12,true,(8243/62500)⟩, ⟨3,5,false,(437551/500000)⟩, ⟨3,13,true,(184209/250000)⟩, ⟨4,11,false,(495503/1000000)⟩, ⟨5,6,true,(15467/125000)⟩, ⟨6,6,false,(416543/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(231817/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(437551/500000)), ((15467/125000),(51981/125000)), ((176673/500000),(322729/500000)), ((21279/50000),(836039/1000000)), ((19597/100000),(161721/250000)), ((702049/1000000),1), ((31/251),(495503/1000000)), ((8243/62500),(477069/1000000)), ((184209/250000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(322729/500000)⟩, ⟨7,9,true,(92883/500000)⟩, ⟨8,8,false,(836039/1000000)⟩, ⟨9,9,true,(19597/100000)⟩, ⟨10,0,false,(231817/500000)⟩, ⟨10,6,false,(51981/125000)⟩, ⟨10,7,true,(176673/500000)⟩, ⟨11,8,true,(21279/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(231817/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(109533/125000)), ((529671/1000000),(109383/125000)), ((529671/1000000),(109533/125000)), ((22613/40000),(437551/500000)), ((15467/125000),(4771/12500)), ((176673/500000),(322729/500000)), ((109803/250000),(156699/200000)), ((19597/100000),(606429/1000000)), ((702049/1000000),1), ((31/251),(495503/1000000)), ((8243/62500),(477069/1000000)), ((184209/250000),1)]
def cutGroup2 : List Cut := [⟨11,9,false,(606429/1000000)⟩, ⟨12,6,false,(4771/12500)⟩, ⟨13,8,false,(156699/200000)⟩, ⟨14,8,true,(109803/250000)⟩, ⟨15,3,false,(437551/500000)⟩, ⟨16,2,false,(109533/125000)⟩, ⟨17,4,false,(109533/125000)⟩, ⟨18,3,false,(109383/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(231817/500000)), ((61871/500000),(469431/1000000)), ((531067/1000000),(109533/125000)), ((264923/500000),(109383/125000)), ((531067/1000000),(109533/125000)), ((113111/200000),(109383/125000)), ((15467/125000),(4771/12500)), ((176673/500000),(322729/500000)), ((109803/250000),(156699/200000)), ((19597/100000),(606429/1000000)), ((702049/1000000),1), ((31/251),(495503/1000000)), ((8243/62500),(477069/1000000)), ((184209/250000),1)]
def cutGroup3 : List Cut := [⟨19,5,false,(109383/125000)⟩, ⟨20,1,true,(61871/500000)⟩, ⟨21,5,true,(113111/200000)⟩, ⟨22,2,true,(53057/100000)⟩, ⟨23,4,true,(531067/1000000)⟩, ⟨24,1,false,(469431/1000000)⟩, ⟨24,3,true,(264923/500000)⟩, ⟨25,2,true,(531067/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1931/15625),(231817/500000)), ((24751/200000),(469431/1000000)), ((531067/1000000),(219061/250000)), ((264923/500000),(109383/125000)), ((132837/250000),(109533/125000)), ((113111/200000),(109383/125000)), ((15467/125000),(4771/12500)), ((176673/500000),(322729/500000)), ((109803/250000),(156699/200000)), ((19597/100000),(606429/1000000)), ((175893/250000),1), ((61793/500000),(495503/1000000)), ((26543/200000),(119201/250000)), ((184209/250000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(1931/15625)⟩, ⟨27,1,true,(24751/200000)⟩, ⟨0,4,true,(132837/250000)⟩, ⟨0,12,false,(119201/250000)⟩, ⟨28,11,true,(61793/500000)⟩, ⟨2,12,true,(26543/200000)⟩, ⟨29,2,false,(219061/250000)⟩, ⟨29,10,true,(175893/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1931/15625),(463247/1000000)), ((24751/200000),(469431/1000000)), ((531067/1000000),(219061/250000)), ((264923/500000),(109383/125000)), ((132837/250000),(109533/125000)), ((113111/200000),(34997/40000)), ((61889/500000),(4771/12500)), ((70703/200000),(645199/1000000)), ((109803/250000),(156699/200000)), ((55069/250000),(606429/1000000)), ((175893/250000),1), ((61793/500000),(493973/1000000)), ((26543/200000),(119201/250000)), ((368743/500000),1)]
def cutGroup5 : List Cut := [⟨3,5,false,(34997/40000)⟩, ⟨3,13,true,(368743/500000)⟩, ⟨4,11,false,(493973/1000000)⟩, ⟨5,6,true,(61889/500000)⟩, ⟨6,7,false,(645199/1000000)⟩, ⟨9,9,true,(55069/250000)⟩, ⟨10,0,false,(463247/1000000)⟩, ⟨10,7,true,(70703/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1931/15625),(463247/1000000)), ((24751/200000),(469431/1000000)), ((132837/250000),(876221/1000000)), ((264923/500000),(34997/40000)), ((132837/250000),(219061/250000)), ((113111/200000),(34997/40000)), ((61889/500000),(381189/1000000)), ((70703/200000),(645199/1000000)), ((225303/500000),(97907/125000)), ((55069/250000),(552717/1000000)), ((175893/250000),1), ((61793/500000),(493973/1000000)), ((26543/200000),(119201/250000)), ((368743/500000),1)]
def cutGroup6 : List Cut := [⟨11,8,true,(225303/500000)⟩, ⟨11,9,false,(552717/1000000)⟩, ⟨12,6,false,(381189/1000000)⟩, ⟨13,8,false,(97907/125000)⟩, ⟨15,3,false,(34997/40000)⟩, ⟨30,2,true,(132837/250000)⟩, ⟨30,4,false,(219061/250000)⟩, ⟨16,2,false,(876221/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123597/1000000),(463247/1000000)), ((61889/500000),(469329/1000000)), ((132837/250000),(876221/1000000)), ((105977/200000),(34997/40000)), ((532181/1000000),(876221/1000000)), ((141431/250000),(34997/40000)), ((61889/500000),(381189/1000000)), ((70703/200000),(645199/1000000)), ((225303/500000),(97907/125000)), ((55069/250000),(552717/1000000)), ((175893/250000),1), ((61793/500000),(493973/1000000)), ((26543/200000),(95351/200000)), ((368743/500000),1)]
def cutGroup7 : List Cut := [⟨17,4,false,(876221/1000000)⟩, ⟨20,1,true,(61889/500000)⟩, ⟨21,5,true,(141431/250000)⟩, ⟨24,1,false,(469329/1000000)⟩, ⟨24,3,true,(105977/200000)⟩, ⟨26,0,true,(123597/1000000)⟩, ⟨0,4,true,(532181/1000000)⟩, ⟨0,12,false,(95351/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123597/1000000),(463247/1000000)), ((61889/500000),(469329/1000000)), ((132837/250000),(876221/1000000)), ((105977/200000),(34997/40000)), ((532181/1000000),(876221/1000000)), ((141431/250000),(874887/1000000)), ((61889/500000),(381189/1000000)), ((70703/200000),(16129/25000)), ((225303/500000),(97907/125000)), ((220289/1000000),(552717/1000000)), ((703847/1000000),1), ((123597/1000000),(98763/200000)), ((66447/500000),(95351/200000)), ((737727/1000000),1)]
def cutGroup8 : List Cut := [⟨28,11,true,(123597/1000000)⟩, ⟨2,12,true,(66447/500000)⟩, ⟨29,10,true,(703847/1000000)⟩, ⟨3,5,false,(874887/1000000)⟩, ⟨3,13,true,(737727/1000000)⟩, ⟨4,11,false,(98763/200000)⟩, ⟨6,7,false,(16129/25000)⟩, ⟨9,9,true,(220289/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123597/1000000),(463191/1000000)), ((61889/500000),(469329/1000000)), ((532181/1000000),(876221/1000000)), ((105977/200000),(874887/1000000)), ((532181/1000000),(876221/1000000)), ((141431/250000),(874887/1000000)), ((61889/500000),(1191/3125)), ((176769/500000),(16129/25000)), ((7042/15625),(783221/1000000)), ((220289/1000000),(110473/200000)), ((703847/1000000),1), ((123597/1000000),(98763/200000)), ((66447/500000),(95351/200000)), ((737727/1000000),1)]
def cutGroup9 : List Cut := [⟨10,0,false,(463191/1000000)⟩, ⟨10,7,true,(176769/500000)⟩, ⟨11,8,true,(7042/15625)⟩, ⟨11,9,false,(110473/200000)⟩, ⟨12,6,false,(1191/3125)⟩, ⟨13,8,false,(783221/1000000)⟩, ⟨15,3,false,(874887/1000000)⟩, ⟨30,2,true,(532181/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨21,5,true,(565747/1000000)⟩, ⟨24,1,false,(93861/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  exact coordinate_bounds p hbox hs hstate40


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((2040603967/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-602774673/31250000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-90454667/1250000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-42316301541/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43547478933/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-9749636799/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((90928477/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-151061/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4178919/200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-12781619019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5495151029/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (42744868903/62500000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨349, false, (817150005569/1000000000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨249, false, (43569578417/50000000000)⟩, ⟨248, false, (32914841319/50000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨123, false, (658302598941/1000000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨59, false, (651454012781/1000000000000)⟩, ⟨58, false, (876403/1000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨48, false, (75129/100000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨349, true, (302986151743/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (354830772041/1000000000000)⟩, ⟨249, true, (67519527759/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (42744868903/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((42744868903/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (75129/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((75129/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (743327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((743327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (817150005569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((817150005569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (9516458163/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((9516458163/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (206327629623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((206327629623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43569578417/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43569578417/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (32914841319/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((32914841319/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (874887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((874887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (658302598941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((658302598941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (752443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((752443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (658302598941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((658302598941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (651454012781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((651454012781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876403/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876403/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65829607509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65829607509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (75129/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((75129/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (413424100399/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((413424100399/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65829607509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65829607509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51495480051/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51495480051/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (9455115459/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((9455115459/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (532181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-532181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (302986151743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-302986151743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (267161981249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-267161981249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (123779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (354830772041/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-354830772041/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (67519527759/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-67519527759/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (54891678409/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-54891678409/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (43672370377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-43672370377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11004519949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11004519949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (532181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-532181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5433953627/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5433953627/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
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
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (477481/250000)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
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

namespace C37
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (11/20) (38/125) (477481/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (11/20) (302986151743/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (302986151743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-302986151743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 62, 69, 68, 17], ⟨25, true, (26369/125000)⟩⟩, ⟨.polynomial 1, [69, 33, 67, 37, 3], ⟨37, true, (101489/1000000)⟩⟩, ⟨.polynomial 2, [52, 36, 48, 43, 12], ⟨146, true, (19129/125000)⟩⟩, ⟨.polynomial 3, [50, 37, 49, 40, 13], ⟨156, true, (12531/100000)⟩⟩, ⟨.polynomial 4, [58, 29, 48, 41, 10], ⟨139, true, (42269/200000)⟩⟩, ⟨.polynomial 5, [55, 30, 49, 36, 11], ⟨149, true, (104149/1000000)⟩⟩, ⟨.polynomial 6, [46, 5, 55, 74, 59, 71, 18], ⟨57, true, (64929/500000)⟩⟩, ⟨.polynomial 7, [61, 70, 41, 6, 53, 75, 22], ⟨236, true, (361/2500)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (361/2500)⟩, ⟨57, true, (64929/500000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨139, true, (42269/200000)⟩, ⟨156, true, (12531/100000)⟩, ⟨146, true, (19129/125000)⟩, ⟨37, true, (101489/1000000)⟩, ⟨25, true, (26369/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 70, 31, 76, 3, 71, 23], ⟨369, true, (18057/125000)⟩⟩, ⟨.polynomial 9, [64, 70, 46, 80, 63, 72, 15], ⟨36, true, (61423/500000)⟩⟩, ⟨.polynomial 10, [61, 71, 41, 81, 60, 73, 16], ⟨46, true, (95637/1000000)⟩⟩, ⟨.polynomial 11, [47, 59, 43, 62, 46, 60, 23], ⟨579, true, (111787/1000000)⟩⟩, ⟨.polynomial 12, [54, 57, 43, 65, 49, 61, 16], ⟨257, true, (54671/500000)⟩⟩, ⟨.polynomial 13, [86, 49, 62, 81, 83, 55, 24], ⟨47, true, (51283/500000)⟩⟩, ⟨.polynomial 14, [0, 49, 71, 56, 78, 50, 33], ⟨479, true, (101683/1000000)⟩⟩, ⟨.polynomial 15, [65, 51, 60, 57, 64, 52, 26], ⟨147, true, (179517/1000000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (179517/1000000)⟩, ⟨479, true, (101683/1000000)⟩, ⟨47, true, (51283/500000)⟩, ⟨257, true, (54671/500000)⟩, ⟨579, true, (111787/1000000)⟩, ⟨46, true, (95637/1000000)⟩, ⟨36, true, (61423/500000)⟩, ⟨369, true, (18057/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 50, 79, 70, 87, 53, 34], ⟨256, true, (361/2500)⟩⟩, ⟨.polynomial 17, [80, 12, 76, 54, 79, 51, 35], ⟨569, true, (18057/125000)⟩⟩, ⟨.polynomial 18, [68, 50, 12, 71, 62, 58, 25], ⟨137, true, (3979/40000)⟩⟩, ⟨.polynomial 19, [93, 49, 87, 68, 18, 59, 30], ⟨47, true, (103343/1000000)⟩⟩, ⟨.polynomial 20, [10, 79, 11], ⟨39, true, (180151/500000)⟩⟩, ⟨.polynomial 21, [1, 79, 47], ⟨48, true, (289343/1000000)⟩⟩, ⟨.polynomial 22, [85, 81, 4], ⟨59, true, (41307/125000)⟩⟩, ⟨.polynomial 23, [76, 10, 59], ⟨235, true, (147671/500000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (147671/500000)⟩, ⟨59, true, (41307/125000)⟩, ⟨48, true, (289343/1000000)⟩, ⟨39, true, (180151/500000)⟩, ⟨47, true, (103343/1000000)⟩, ⟨137, true, (3979/40000)⟩, ⟨569, true, (18057/125000)⟩, ⟨256, true, (361/2500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 70, 58], ⟨123, true, (413/1250)⟩⟩, ⟨.polynomial 25, [61, 57, 13], ⟨359, true, (297787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 69, 85, 97, 94, 2, 0], ⟨356, true, (342413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 67, 7, 25, 4, 1, 55], ⟨579, true, (9093/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 64, 21, 26, 6, 67, 57], ⟨478, true, (113839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 65, 22, 27, 89, 24, 54], ⟨179, true, (110539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 64, 91, 20, 95, 72, 61], ⟨456, true, (26283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 65, 92, 21, 8, 5, 56], ⟨569, true, (155477/1000000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (155477/1000000)⟩, ⟨456, true, (26283/200000)⟩, ⟨179, true, (110539/1000000)⟩, ⟨478, true, (113839/1000000)⟩, ⟨579, true, (9093/62500)⟩, ⟨356, true, (342413/1000000)⟩, ⟨359, true, (297787/1000000)⟩, ⟨123, true, (413/1250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [50, 66, 93, 22, 89, 64, 2], ⟨679, true, (122549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [49, 4, 91, 13, 107, 89, 85], ⟨237, true, (14503/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [49, 30, 95, 97, 108, 10, 9], ⟨236, true, (38781/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [50, 31, 96, 98, 108, 86, 85], ⟨246, true, (226981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [49, 4, 95, 99, 104, 15], ⟨36, true, (7963/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [50, 5, 96, 100, 56, 39], ⟨356, false, (732163/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [51, 6, 97, 101, 52, 38], ⟨568, false, (180953/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 79, 88, 5, 110, 2, 28], ⟨67, true, (3933/40000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (3933/40000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨36, true, (7963/62500)⟩, ⟨246, true, (226981/1000000)⟩, ⟨236, true, (38781/250000)⟩, ⟨237, true, (14503/125000)⟩, ⟨679, true, (122549/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (3933/40000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨36, true, (7963/62500)⟩, ⟨246, true, (226981/1000000)⟩, ⟨236, true, (38781/250000)⟩, ⟨237, true, (14503/125000)⟩, ⟨679, true, (122549/1000000)⟩, ⟨569, true, (155477/1000000)⟩, ⟨456, true, (26283/200000)⟩, ⟨579, true, (9093/62500)⟩, ⟨356, true, (342413/1000000)⟩, ⟨123, true, (413/1250)⟩, ⟨137, true, (3979/40000)⟩, ⟨256, true, (361/2500)⟩, ⟨147, true, (179517/1000000)⟩, ⟨479, true, (101683/1000000)⟩, ⟨46, true, (95637/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨139, true, (42269/200000)⟩, ⟨146, true, (19129/125000)⟩, ⟨25, true, (26369/125000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨349, false, (817150005569/1000000000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨248, false, (32914841319/50000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨123, false, (658302598941/1000000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨349, true, (302986151743/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (67519527759/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 21, 23, 24, 25, 29, 34, 35, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 89, 90, 92, 96, 99, 100, 101, 103, 105, 107, 108, 109, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [32, 54, 60, 6, 14, 11, 9], ⟨567, true, (163057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [33, 55, 61, 7, 58, 20, 19], ⟨179, true, (71997/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [32, 51, 60, 7, 61, 54, 20], ⟨469, true, (165219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [32, 23, 61, 7, 31, 25], ⟨468, false, (655163/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [30, 44, 60, 62, 10, 17, 51], ⟨367, true, (19753/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [31, 45, 61, 63, 65, 20, 21], ⟨467, true, (55803/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [30, 22, 53, 60, 18, 67, 63], ⟨127, true, (63223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 23, 54, 61, 56, 27, 47], ⟨167, true, (12479/125000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (12479/125000)⟩, ⟨127, true, (63223/200000)⟩, ⟨467, true, (55803/500000)⟩, ⟨367, true, (19753/200000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨469, true, (165219/1000000)⟩, ⟨179, true, (71997/500000)⟩, ⟨567, true, (163057/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 7, 3, 58, 61, 53, 51], ⟨478, true, (933/8000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [32, 19, 56, 59, 84, 30, 80], ⟨27, true, (32757/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 49, 1, 4, 73, 15, 72], ⟨237, true, (130461/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [12, 50, 52, 10, 81, 14, 80], ⟨37, true, (153849/1000000)⟩⟩, ⟨.polynomial 26, [24, 38], ⟨239, true, (124043/500000)⟩⟩, ⟨.polynomial 27, [30, 77, 10], ⟨49, true, (5529/15625)⟩⟩, ⟨.polynomial 28, [81, 78, 22], ⟨59, true, (341477/1000000)⟩⟩, ⟨.polynomial 29, [15, 79, 22], ⟨79, true, (156937/500000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (156937/500000)⟩, ⟨59, true, (341477/1000000)⟩, ⟨49, true, (5529/15625)⟩, ⟨239, true, (124043/500000)⟩, ⟨37, true, (153849/1000000)⟩, ⟨237, true, (130461/1000000)⟩, ⟨27, true, (32757/250000)⟩, ⟨478, true, (933/8000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [5, 76, 70], ⟨234, true, (316461/1000000)⟩⟩, ⟨.polynomial 31, [22, 75, 66], ⟨123, true, (85281/250000)⟩⟩, ⟨.polynomial 32, [68, 13, 17], ⟨356, true, (177411/500000)⟩⟩, ⟨.polynomial 33, [69, 66, 29], ⟨359, true, (10359/31250)⟩⟩, ⟨.polynomial 34, [14, 11, 59], ⟨468, true, (321231/1000000)⟩⟩, ⟨.polynomial 0, [96, 6, 92, 91, 55], ⟨25, true, (217979/1000000)⟩⟩, ⟨.polynomial 4, [4, 64, 79, 73, 49], ⟨139, true, (43669/200000)⟩⟩, ⟨.polynomial 35, [74, 87, 72, 8, 4, 88, 57], ⟨156, true, (138173/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (138173/1000000)⟩, ⟨139, true, (43669/200000)⟩, ⟨25, true, (217979/1000000)⟩, ⟨468, true, (321231/1000000)⟩, ⟨359, true, (10359/31250)⟩, ⟨356, true, (177411/500000)⟩, ⟨123, true, (85281/250000)⟩, ⟨234, true, (316461/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [94, 82, 5, 97, 91, 6, 51], ⟨36, true, (138391/1000000)⟩⟩, ⟨.polynomial 37, [93, 83, 34, 98, 92, 86, 52], ⟨46, true, (96503/1000000)⟩⟩, ⟨.polynomial 12, [81, 19, 72, 15, 77, 86, 51], ⟨257, true, (119951/1000000)⟩⟩, ⟨.polynomial 13, [101, 77, 87, 97, 17, 82, 58], ⟨47, true, (54411/500000)⟩⟩, ⟨.polynomial 14, [0, 8, 12, 83, 14, 78, 64], ⟨479, true, (24613/200000)⟩⟩, ⟨.polynomial 15, [90, 79, 22, 84, 89, 80, 60], ⟨147, true, (92811/500000)⟩⟩, ⟨.polynomial 38, [105, 38, 17, 97, 101, 11, 64], ⟨256, true, (165117/1000000)⟩⟩, ⟨.polynomial 39, [5, 95, 28], ⟨49, true, (177361/500000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (177361/500000)⟩, ⟨256, true, (165117/1000000)⟩, ⟨147, true, (92811/500000)⟩, ⟨479, true, (24613/200000)⟩, ⟨47, true, (54411/500000)⟩, ⟨257, true, (119951/1000000)⟩, ⟨46, true, (96503/1000000)⟩, ⟨36, true, (138391/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (177361/500000)⟩, ⟨256, true, (165117/1000000)⟩, ⟨147, true, (92811/500000)⟩, ⟨479, true, (24613/200000)⟩, ⟨47, true, (54411/500000)⟩, ⟨257, true, (119951/1000000)⟩, ⟨46, true, (96503/1000000)⟩, ⟨36, true, (138391/1000000)⟩, ⟨156, true, (138173/1000000)⟩, ⟨139, true, (43669/200000)⟩, ⟨25, true, (217979/1000000)⟩, ⟨468, true, (321231/1000000)⟩, ⟨359, true, (10359/31250)⟩, ⟨123, true, (85281/250000)⟩, ⟨234, true, (316461/1000000)⟩, ⟨79, true, (156937/500000)⟩, ⟨59, true, (341477/1000000)⟩, ⟨37, true, (153849/1000000)⟩, ⟨237, true, (130461/1000000)⟩, ⟨27, true, (32757/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨127, true, (63223/200000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨179, true, (71997/500000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 24, 25, 28, 30, 33, 34, 50, 55, 57, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [18, 5, 49], ⟨235, true, (85853/250000)⟩⟩, ⟨.polynomial 40, [53, 47, 4], ⟨349, true, (61813/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [40, 56, 62, 70, 68, 1, 14], ⟨356, true, (373313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [41, 57, 63, 71, 20, 21, 49], ⟨367, true, (112339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [41, 56, 8, 21, 20, 16, 47], ⟨579, true, (30509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 53, 67, 12, 69, 58, 50], ⟨456, true, (131447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [41, 54, 68, 13, 6, 4, 32], ⟨469, true, (168497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [42, 55, 69, 14, 23, 19, 49], ⟨569, true, (32359/200000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (32359/200000)⟩, ⟨469, true, (168497/1000000)⟩, ⟨456, true, (131447/1000000)⟩, ⟨579, true, (30509/200000)⟩, ⟨367, true, (112339/1000000)⟩, ⟨356, true, (373313/1000000)⟩, ⟨349, true, (61813/200000)⟩, ⟨235, true, (85853/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [43, 56, 70, 15, 23, 54, 31], ⟨679, true, (134923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [42, 17, 71, 72, 80, 8, 22], ⟨236, true, (16343/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [43, 18, 72, 73, 29, 15, 31], ⟨267, true, (37497/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [43, 63, 68, 29, 12, 8, 5], ⟨567, true, (42593/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [44, 64, 69, 30, 67, 21, 38], ⟨179, true, (144983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [44, 62, 18, 31, 81, 20, 76], ⟨67, true, (25059/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [43, 54, 68, 70, 71, 16, 17], ⟨467, true, (116979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 3, 11, 64, 66, 59, 26], ⟨478, true, (12199/100000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (12199/100000)⟩, ⟨467, true, (116979/1000000)⟩, ⟨67, true, (25059/250000)⟩, ⟨179, true, (144983/1000000)⟩, ⟨567, true, (42593/250000)⟩, ⟨267, true, (37497/250000)⟩, ⟨236, true, (16343/100000)⟩, ⟨679, true, (134923/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [43, 11, 62, 65, 87, 26, 83], ⟨27, true, (131907/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [39, 56, 1, 2, 31, 7, 76], ⟨237, true, (68917/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 57, 59, 6, 84, 25, 83], ⟨37, true, (7763/50000)⟩⟩, ⟨.polynomial 26, [32, 48], ⟨239, true, (256139/1000000)⟩⟩, ⟨.polynomial 27, [26, 80, 13], ⟨49, true, (179/500)⟩⟩, ⟨.polynomial 28, [84, 81, 13], ⟨59, true, (69559/200000)⟩⟩, ⟨.polynomial 29, [8, 82, 13], ⟨79, true, (328159/1000000)⟩⟩, ⟨.polynomial 30, [5, 80, 75], ⟨234, true, (161917/500000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (161917/500000)⟩, ⟨79, true, (328159/1000000)⟩, ⟨59, true, (69559/200000)⟩, ⟨49, true, (179/500)⟩, ⟨239, true, (256139/1000000)⟩, ⟨37, true, (7763/50000)⟩, ⟨237, true, (68917/500000)⟩, ⟨27, true, (131907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [14, 80, 72], ⟨123, true, (34943/100000)⟩⟩, ⟨.polynomial 41, [81, 14, 45], ⟨127, true, (17141/50000)⟩⟩, ⟨.polynomial 32, [75, 22, 14], ⟨356, true, (375711/1000000)⟩⟩, ⟨.polynomial 33, [76, 73, 22], ⟨359, true, (67709/200000)⟩⟩, ⟨.polynomial 34, [13, 12, 67], ⟨468, true, (331969/1000000)⟩⟩, ⟨.polynomial 0, [100, 7, 96, 95, 63], ⟨25, true, (21869/100000)⟩⟩, ⟨.polynomial 4, [5, 72, 85, 80, 60], ⟨139, true, (219281/1000000)⟩⟩, ⟨.polynomial 35, [81, 91, 79, 9, 4, 92, 65], ⟨156, true, (141233/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (141233/1000000)⟩, ⟨139, true, (219281/1000000)⟩, ⟨25, true, (21869/100000)⟩, ⟨468, true, (331969/1000000)⟩, ⟨359, true, (67709/200000)⟩, ⟨356, true, (375711/1000000)⟩, ⟨127, true, (17141/50000)⟩, ⟨123, true, (34943/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (141233/1000000)⟩, ⟨139, true, (219281/1000000)⟩, ⟨25, true, (21869/100000)⟩, ⟨468, true, (331969/1000000)⟩, ⟨359, true, (67709/200000)⟩, ⟨356, true, (375711/1000000)⟩, ⟨127, true, (17141/50000)⟩, ⟨123, true, (34943/100000)⟩, ⟨234, true, (161917/500000)⟩, ⟨79, true, (328159/1000000)⟩, ⟨59, true, (69559/200000)⟩, ⟨49, true, (179/500)⟩, ⟨239, true, (256139/1000000)⟩, ⟨37, true, (7763/50000)⟩, ⟨237, true, (68917/500000)⟩, ⟨27, true, (131907/1000000)⟩, ⟨179, true, (144983/1000000)⟩, ⟨569, true, (32359/200000)⟩, ⟨469, true, (168497/1000000)⟩, ⟨456, true, (131447/1000000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 24, 25, 26, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [64, 54, 5, 67, 61, 7, 28], ⟨36, true, (141681/1000000)⟩⟩, ⟨.polynomial 37, [63, 55, 20, 68, 62, 57, 29], ⟨46, true, (96507/1000000)⟩⟩, ⟨.polynomial 12, [53, 8, 45, 16, 50, 57, 28], ⟨257, true, (124783/1000000)⟩⟩, ⟨.polynomial 13, [71, 50, 58, 67, 18, 54, 32], ⟨47, true, (108967/1000000)⟩⟩, ⟨.polynomial 14, [0, 8, 13, 55, 15, 51, 38], ⟨479, true, (15807/125000)⟩⟩, ⟨.polynomial 15, [61, 52, 11, 56, 60, 53, 34], ⟨147, true, (38003/200000)⟩⟩, ⟨.polynomial 38, [75, 23, 18, 67, 71, 11, 38], ⟨256, true, (173781/1000000)⟩⟩, ⟨.polynomial 39, [5, 65, 25], ⟨49, true, (89501/250000)⟩⟩]
def state13 : List Endpoint := [⟨49, true, (89501/250000)⟩, ⟨256, true, (173781/1000000)⟩, ⟨147, true, (38003/200000)⟩, ⟨479, true, (15807/125000)⟩, ⟨47, true, (108967/1000000)⟩, ⟨257, true, (124783/1000000)⟩, ⟨46, true, (96507/1000000)⟩, ⟨36, true, (141681/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [22, 5, 55], ⟨235, true, (355617/1000000)⟩⟩, ⟨.polynomial 40, [59, 53, 4], ⟨349, true, (39057/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 62, 68, 76, 74, 1, 14], ⟨356, true, (75999/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [47, 63, 69, 77, 24, 25, 55], ⟨367, true, (114067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 62, 8, 25, 22, 16, 53], ⟨579, true, (154233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [46, 59, 73, 12, 75, 64, 56], ⟨456, true, (131453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 60, 74, 13, 6, 4, 38], ⟨469, true, (1059/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 61, 75, 14, 25, 19, 55], ⟨569, true, (40921/250000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (40921/250000)⟩, ⟨469, true, (1059/6250)⟩, ⟨456, true, (131453/1000000)⟩, ⟨579, true, (154233/1000000)⟩, ⟨367, true, (114067/1000000)⟩, ⟨356, true, (75999/200000)⟩, ⟨349, true, (39057/125000)⟩, ⟨235, true, (355617/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 62, 76, 15, 25, 60, 32], ⟨679, true, (137409/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 17, 77, 78, 86, 8, 24], ⟨236, true, (166327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 18, 78, 79, 33, 15, 24], ⟨267, true, (78557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 69, 74, 33, 12, 8, 5], ⟨567, true, (2696/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [50, 70, 75, 34, 73, 21, 44], ⟨179, true, (29023/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 68, 18, 35, 87, 20, 82], ⟨67, true, (101073/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [49, 60, 74, 76, 77, 16, 17], ⟨467, true, (237/2000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 3, 11, 70, 72, 65, 26], ⟨478, true, (61677/500000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (61677/500000)⟩, ⟨467, true, (237/2000)⟩, ⟨67, true, (101073/1000000)⟩, ⟨179, true, (29023/200000)⟩, ⟨567, true, (2696/15625)⟩, ⟨267, true, (78557/500000)⟩, ⟨236, true, (166327/1000000)⟩, ⟨679, true, (137409/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [49, 11, 68, 71, 93, 26, 89], ⟨27, true, (32999/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [46, 62, 1, 2, 33, 7, 82], ⟨237, true, (34893/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [48, 63, 65, 6, 90, 25, 89], ⟨37, true, (155683/1000000)⟩⟩, ⟨.polynomial 26, [34, 54], ⟨239, true, (2099/8000)⟩⟩, ⟨.polynomial 27, [26, 86, 13], ⟨49, true, (358947/1000000)⟩⟩, ⟨.polynomial 28, [90, 87, 13], ⟨59, true, (87421/250000)⟩⟩, ⟨.polynomial 29, [8, 88, 13], ⟨79, true, (165741/500000)⟩⟩, ⟨.polynomial 30, [5, 86, 81], ⟨234, true, (81393/250000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (81393/250000)⟩, ⟨79, true, (165741/500000)⟩, ⟨59, true, (87421/250000)⟩, ⟨49, true, (358947/1000000)⟩, ⟨239, true, (2099/8000)⟩, ⟨37, true, (155683/1000000)⟩, ⟨237, true, (34893/250000)⟩, ⟨27, true, (32999/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨234, true, (81393/250000)⟩, ⟨79, true, (165741/500000)⟩, ⟨59, true, (87421/250000)⟩, ⟨49, true, (358947/1000000)⟩, ⟨239, true, (2099/8000)⟩, ⟨37, true, (155683/1000000)⟩, ⟨237, true, (34893/250000)⟩, ⟨27, true, (32999/250000)⟩, ⟨478, true, (61677/500000)⟩, ⟨467, true, (237/2000)⟩, ⟨179, true, (29023/200000)⟩, ⟨267, true, (78557/500000)⟩, ⟨236, true, (166327/1000000)⟩, ⟨569, true, (40921/250000)⟩, ⟨469, true, (1059/6250)⟩, ⟨456, true, (131453/1000000)⟩, ⟨579, true, (154233/1000000)⟩, ⟨356, true, (75999/200000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 21, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [12, 52, 44], ⟨123, true, (352327/1000000)⟩⟩, ⟨.polynomial 41, [53, 12, 19], ⟨127, true, (174973/500000)⟩⟩, ⟨.polynomial 33, [47, 44, 18], ⟨359, true, (340233/1000000)⟩⟩, ⟨.polynomial 34, [12, 11, 38], ⟨468, true, (167427/500000)⟩⟩, ⟨.polynomial 0, [71, 6, 67, 66, 34], ⟨25, true, (109451/500000)⟩⟩, ⟨.polynomial 4, [4, 43, 56, 51, 31], ⟨139, true, (27451/125000)⟩⟩, ⟨.polynomial 35, [52, 62, 50, 8, 23, 63, 36], ⟨156, true, (17741/125000)⟩⟩, ⟨.polynomial 36, [69, 59, 24, 72, 66, 6, 33], ⟨36, true, (14249/100000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (14249/100000)⟩, ⟨156, true, (17741/125000)⟩, ⟨139, true, (27451/125000)⟩, ⟨25, true, (109451/500000)⟩, ⟨468, true, (167427/500000)⟩, ⟨359, true, (340233/1000000)⟩, ⟨127, true, (174973/500000)⟩, ⟨123, true, (352327/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [68, 60, 23, 73, 67, 62, 34], ⟨46, true, (24127/250000)⟩⟩, ⟨.polynomial 12, [58, 7, 50, 15, 55, 62, 33], ⟨257, true, (3151/25000)⟩⟩, ⟨.polynomial 13, [76, 55, 63, 72, 17, 59, 37], ⟨47, true, (108981/1000000)⟩⟩, ⟨.polynomial 14, [0, 8, 12, 60, 14, 56, 43], ⟨479, true, (127241/1000000)⟩⟩, ⟨.polynomial 15, [66, 57, 10, 61, 65, 58, 39], ⟨147, true, (191187/1000000)⟩⟩, ⟨.polynomial 38, [80, 26, 17, 72, 76, 30, 43], ⟨256, true, (176141/1000000)⟩⟩, ⟨.polynomial 39, [5, 70, 28], ⟨49, true, (89737/250000)⟩⟩, ⟨.polynomial 23, [21, 5, 60], ⟨235, true, (89653/250000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (89653/250000)⟩, ⟨49, true, (89737/250000)⟩, ⟨256, true, (176141/1000000)⟩, ⟨147, true, (191187/1000000)⟩, ⟨479, true, (127241/1000000)⟩, ⟨47, true, (108981/1000000)⟩, ⟨257, true, (3151/25000)⟩, ⟨46, true, (24127/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [64, 58, 4], ⟨349, true, (313241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [51, 67, 73, 81, 79, 1, 14], ⟨356, true, (47701/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [52, 68, 74, 82, 23, 24, 60], ⟨367, true, (28623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [52, 67, 8, 24, 21, 16, 58], ⟨579, true, (77337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 64, 78, 12, 80, 69, 61], ⟨456, true, (26291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 65, 79, 13, 6, 4, 43], ⟨469, true, (42421/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [53, 66, 80, 14, 24, 19, 60], ⟨569, true, (16419/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 67, 81, 15, 24, 65, 33], ⟨679, true, (137971/1000000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (137971/1000000)⟩, ⟨569, true, (16419/100000)⟩, ⟨469, true, (42421/250000)⟩, ⟨456, true, (26291/200000)⟩, ⟨579, true, (77337/500000)⟩, ⟨367, true, (28623/250000)⟩, ⟨356, true, (47701/125000)⟩, ⟨349, true, (313241/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [53, 17, 82, 83, 91, 8, 23], ⟨236, true, (4179/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [54, 18, 83, 84, 32, 15, 23], ⟨267, true, (39739/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [54, 74, 79, 32, 12, 8, 5], ⟨567, true, (173107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [55, 75, 80, 33, 78, 21, 49], ⟨179, true, (145161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [55, 73, 18, 34, 92, 20, 87], ⟨67, true, (101289/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [54, 65, 79, 81, 82, 16, 17], ⟨467, true, (118883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 3, 11, 75, 77, 70, 26], ⟨478, true, (3093/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 11, 73, 76, 98, 26, 94], ⟨27, true, (132023/1000000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (132023/1000000)⟩, ⟨478, true, (3093/25000)⟩, ⟨467, true, (118883/1000000)⟩, ⟨67, true, (101289/1000000)⟩, ⟨179, true, (145161/1000000)⟩, ⟨567, true, (173107/1000000)⟩, ⟨267, true, (39739/250000)⟩, ⟨236, true, (4179/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (132023/1000000)⟩, ⟨478, true, (3093/25000)⟩, ⟨467, true, (118883/1000000)⟩, ⟨67, true, (101289/1000000)⟩, ⟨179, true, (145161/1000000)⟩, ⟨567, true, (173107/1000000)⟩, ⟨267, true, (39739/250000)⟩, ⟨236, true, (4179/25000)⟩, ⟨679, true, (137971/1000000)⟩, ⟨569, true, (16419/100000)⟩, ⟨469, true, (42421/250000)⟩, ⟨456, true, (26291/200000)⟩, ⟨579, true, (77337/500000)⟩, ⟨356, true, (47701/125000)⟩, ⟨46, true, (24127/250000)⟩, ⟨36, true, (14249/100000)⟩, ⟨123, true, (352327/1000000)⟩, ⟨234, true, (81393/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 23, 24, 31, 32, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [19, 35, 1, 2, 17, 7, 55], ⟨237, true, (140017/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [21, 36, 38, 6, 63, 16, 62], ⟨37, true, (155787/1000000)⟩⟩, ⟨.polynomial 26, [18, 27], ⟨239, true, (264551/1000000)⟩⟩, ⟨.polynomial 27, [17, 59, 13], ⟨49, true, (44899/125000)⟩⟩, ⟨.polynomial 28, [63, 60, 13], ⟨59, true, (35019/100000)⟩⟩, ⟨.polynomial 29, [8, 61, 13], ⟨79, true, (16613/50000)⟩⟩, ⟨.polynomial 30, [5, 59, 54], ⟨234, true, (326017/1000000)⟩⟩, ⟨.polynomial 31, [14, 59, 51], ⟨123, true, (8829/25000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (8829/25000)⟩, ⟨234, true, (326017/1000000)⟩, ⟨79, true, (16613/50000)⟩, ⟨59, true, (35019/100000)⟩, ⟨49, true, (44899/125000)⟩, ⟨239, true, (264551/1000000)⟩, ⟨37, true, (155787/1000000)⟩, ⟨237, true, (140017/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [60, 14, 26], ⟨127, true, (87947/250000)⟩⟩, ⟨.polynomial 33, [54, 51, 21], ⟨359, true, (170337/500000)⟩⟩, ⟨.polynomial 34, [12, 11, 45], ⟨468, true, (335603/1000000)⟩⟩, ⟨.polynomial 0, [78, 6, 74, 73, 41], ⟨25, true, (218959/1000000)⟩⟩, ⟨.polynomial 4, [4, 50, 63, 58, 38], ⟨139, true, (109851/500000)⟩⟩, ⟨.polynomial 35, [59, 69, 57, 8, 26, 70, 43], ⟨156, true, (71083/500000)⟩⟩, ⟨.polynomial 36, [76, 66, 27, 79, 73, 6, 40], ⟨36, true, (28553/200000)⟩⟩, ⟨.polynomial 12, [64, 6, 56, 14, 61, 68, 39], ⟨257, true, (31591/250000)⟩⟩]
def state22 : List Endpoint := [⟨257, true, (31591/250000)⟩, ⟨36, true, (28553/200000)⟩, ⟨156, true, (71083/500000)⟩, ⟨139, true, (109851/500000)⟩, ⟨25, true, (218959/1000000)⟩, ⟨468, true, (335603/1000000)⟩, ⟨359, true, (170337/500000)⟩, ⟨127, true, (87947/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [82, 61, 69, 78, 16, 65, 43], ⟨47, true, (54493/500000)⟩⟩, ⟨.polynomial 14, [0, 7, 11, 66, 13, 62, 49], ⟨479, true, (63717/500000)⟩⟩, ⟨.polynomial 15, [72, 63, 9, 67, 71, 64, 45], ⟨147, true, (19149/100000)⟩⟩, ⟨.polynomial 38, [86, 28, 16, 78, 82, 32, 49], ⟨256, true, (176987/1000000)⟩⟩, ⟨.polynomial 23, [19, 4, 65], ⟨235, true, (359381/1000000)⟩⟩, ⟨.polynomial 40, [69, 63, 3], ⟨349, true, (156717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 72, 78, 86, 84, 1, 12], ⟨356, true, (382027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 73, 79, 87, 21, 22, 65], ⟨367, true, (573/5000)⟩⟩]
def state23 : List Endpoint := [⟨367, true, (573/5000)⟩, ⟨356, true, (382027/1000000)⟩, ⟨349, true, (156717/500000)⟩, ⟨235, true, (359381/1000000)⟩, ⟨256, true, (176987/1000000)⟩, ⟨147, true, (19149/100000)⟩, ⟨479, true, (63717/500000)⟩, ⟨47, true, (54493/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [57, 72, 7, 22, 19, 14, 63], ⟨579, true, (154791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 69, 83, 10, 21, 3, 47], ⟨469, true, (84873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 70, 84, 11, 21, 16, 64], ⟨569, true, (41081/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 71, 85, 12, 21, 69, 31], ⟨679, true, (138113/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [57, 14, 86, 87, 95, 7, 20], ⟨236, true, (83693/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [58, 15, 87, 88, 29, 13, 20], ⟨267, true, (19929/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [58, 78, 83, 29, 10, 7, 41], ⟨567, true, (86643/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [59, 79, 84, 30, 82, 18, 53], ⟨179, true, (5807/40000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (5807/40000)⟩, ⟨567, true, (86643/500000)⟩, ⟨267, true, (19929/125000)⟩, ⟨236, true, (83693/500000)⟩, ⟨679, true, (138113/1000000)⟩, ⟨569, true, (41081/250000)⟩, ⟨469, true, (84873/500000)⟩, ⟨579, true, (154791/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [59, 77, 16, 31, 96, 17, 91], ⟨67, true, (101357/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [58, 69, 83, 85, 86, 14, 15], ⟨467, true, (5949/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 3, 10, 79, 81, 74, 23], ⟨478, true, (24763/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 10, 77, 80, 102, 23, 98], ⟨27, true, (13203/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [55, 71, 1, 2, 29, 7, 91], ⟨237, true, (70067/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [57, 72, 74, 6, 99, 22, 98], ⟨37, true, (77911/500000)⟩⟩, ⟨.polynomial 26, [30, 63], ⟨239, true, (33147/125000)⟩⟩, ⟨.polynomial 27, [53, 95, 13], ⟨49, true, (179627/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (179627/500000)⟩, ⟨239, true, (33147/125000)⟩, ⟨37, true, (77911/500000)⟩, ⟨237, true, (70067/500000)⟩, ⟨27, true, (13203/100000)⟩, ⟨478, true, (24763/200000)⟩, ⟨467, true, (5949/50000)⟩, ⟨67, true, (101357/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨49, true, (179627/500000)⟩, ⟨239, true, (33147/125000)⟩, ⟨37, true, (77911/500000)⟩, ⟨237, true, (70067/500000)⟩, ⟨27, true, (13203/100000)⟩, ⟨478, true, (24763/200000)⟩, ⟨467, true, (5949/50000)⟩, ⟨67, true, (101357/1000000)⟩, ⟨179, true, (5807/40000)⟩, ⟨267, true, (19929/125000)⟩, ⟨236, true, (83693/500000)⟩, ⟨679, true, (138113/1000000)⟩, ⟨569, true, (41081/250000)⟩, ⟨579, true, (154791/1000000)⟩, ⟨356, true, (382027/1000000)⟩, ⟨46, true, (24127/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨359, false, (743327/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [57, 54, 12], ⟨59, true, (87581/250000)⟩⟩, ⟨.polynomial 29, [8, 55, 12], ⟨79, true, (33247/100000)⟩⟩, ⟨.polynomial 30, [5, 53, 48], ⟨234, true, (163067/500000)⟩⟩, ⟨.polynomial 31, [13, 53, 45], ⟨123, true, (176693/500000)⟩⟩, ⟨.polynomial 41, [54, 13, 20], ⟨127, true, (44033/125000)⟩⟩, ⟨.polynomial 33, [48, 45, 18], ⟨359, true, (340791/1000000)⟩⟩, ⟨.polynomial 34, [12, 11, 39], ⟨468, true, (67159/200000)⟩⟩, ⟨.polynomial 0, [72, 6, 68, 67, 35], ⟨25, true, (109487/500000)⟩⟩]
def state26 : List Endpoint := [⟨25, true, (109487/500000)⟩, ⟨468, true, (67159/200000)⟩, ⟨359, true, (340791/1000000)⟩, ⟨127, true, (44033/125000)⟩, ⟨123, true, (176693/500000)⟩, ⟨234, true, (163067/500000)⟩, ⟨79, true, (33247/100000)⟩, ⟨59, true, (87581/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [4, 44, 57, 52, 32], ⟨139, true, (219727/1000000)⟩⟩, ⟨.polynomial 35, [53, 63, 51, 8, 23, 64, 37], ⟨156, true, (35557/250000)⟩⟩, ⟨.polynomial 36, [70, 60, 24, 73, 67, 6, 34], ⟨36, true, (71419/500000)⟩⟩, ⟨.polynomial 12, [58, 6, 50, 14, 55, 62, 33], ⟨257, true, (7903/62500)⟩⟩, ⟨.polynomial 13, [76, 55, 63, 72, 16, 59, 37], ⟨47, true, (108987/1000000)⟩⟩, ⟨.polynomial 14, [0, 7, 11, 60, 13, 56, 43], ⟨479, true, (25497/200000)⟩⟩, ⟨.polynomial 15, [66, 57, 9, 61, 65, 58, 39], ⟨147, true, (191569/1000000)⟩⟩, ⟨.polynomial 38, [80, 27, 16, 72, 76, 29, 43], ⟨256, true, (177213/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (177213/1000000)⟩, ⟨147, true, (191569/1000000)⟩, ⟨479, true, (25497/200000)⟩, ⟨47, true, (108987/1000000)⟩, ⟨257, true, (7903/62500)⟩, ⟨36, true, (71419/500000)⟩, ⟨156, true, (35557/250000)⟩, ⟨139, true, (219727/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [19, 4, 59], ⟨235, true, (179791/500000)⟩⟩, ⟨.polynomial 40, [63, 57, 3], ⟨349, true, (62697/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [50, 66, 72, 80, 78, 1, 12], ⟨356, true, (382137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [51, 67, 73, 81, 21, 22, 59], ⟨367, true, (11463/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [51, 66, 7, 22, 19, 14, 57], ⟨579, true, (77411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 63, 77, 10, 79, 68, 60], ⟨456, true, (2054/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 64, 78, 11, 22, 4, 42], ⟨469, true, (84881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [52, 65, 79, 12, 22, 17, 59], ⟨569, true, (164359/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (164359/1000000)⟩, ⟨469, true, (84881/500000)⟩, ⟨456, true, (2054/15625)⟩, ⟨579, true, (77411/500000)⟩, ⟨367, true, (11463/100000)⟩, ⟨356, true, (382137/1000000)⟩, ⟨349, true, (62697/200000)⟩, ⟨235, true, (179791/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 66, 80, 13, 22, 64, 32], ⟨679, true, (138151/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [52, 15, 81, 82, 90, 8, 21], ⟨236, true, (83723/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 16, 82, 83, 30, 14, 21], ⟨267, true, (31911/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [53, 73, 78, 30, 11, 8, 5], ⟨567, true, (86667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [54, 74, 79, 31, 77, 19, 48], ⟨179, true, (72589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [54, 72, 17, 32, 91, 18, 86], ⟨67, true, (811/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [53, 64, 78, 80, 81, 15, 16], ⟨467, true, (23801/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 3, 11, 74, 76, 69, 24], ⟨478, true, (387/3125)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (387/3125)⟩, ⟨467, true, (23801/200000)⟩, ⟨67, true, (811/8000)⟩, ⟨179, true, (72589/500000)⟩, ⟨567, true, (86667/500000)⟩, ⟨267, true, (31911/200000)⟩, ⟨236, true, (83723/500000)⟩, ⟨679, true, (138151/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [53, 11, 72, 75, 97, 24, 93], ⟨27, true, (2063/15625)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [50, 66, 1, 2, 30, 7, 86], ⟨237, true, (28033/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [52, 67, 69, 6, 94, 23, 93], ⟨37, true, (19479/125000)⟩⟩, ⟨.polynomial 26, [31, 58], ⟨239, true, (132673/500000)⟩⟩, ⟨.polynomial 27, [51, 90, 13], ⟨49, true, (35927/100000)⟩⟩, ⟨.polynomial 28, [94, 91, 13], ⟨59, true, (350359/1000000)⟩⟩, ⟨.polynomial 29, [8, 92, 13], ⟨79, true, (166263/500000)⟩⟩, ⟨.polynomial 30, [5, 90, 85], ⟨234, true, (65233/200000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (65233/200000)⟩, ⟨79, true, (166263/500000)⟩, ⟨59, true, (350359/1000000)⟩, ⟨49, true, (35927/100000)⟩, ⟨239, true, (132673/500000)⟩, ⟨37, true, (19479/125000)⟩, ⟨237, true, (28033/200000)⟩, ⟨27, true, (2063/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨234, true, (65233/200000)⟩, ⟨79, true, (166263/500000)⟩, ⟨59, true, (350359/1000000)⟩, ⟨49, true, (35927/100000)⟩, ⟨239, true, (132673/500000)⟩, ⟨37, true, (19479/125000)⟩, ⟨237, true, (28033/200000)⟩, ⟨27, true, (2063/15625)⟩, ⟨478, true, (387/3125)⟩, ⟨467, true, (23801/200000)⟩, ⟨179, true, (72589/500000)⟩, ⟨267, true, (31911/200000)⟩, ⟨236, true, (83723/500000)⟩, ⟨569, true, (164359/1000000)⟩, ⟨456, true, (2054/15625)⟩, ⟨579, true, (77411/500000)⟩, ⟨356, true, (382137/1000000)⟩, ⟨47, true, (108987/1000000)⟩, ⟨46, true, (24127/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 18, 19, 21, 27, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [12, 52, 44], ⟨123, true, (176723/500000)⟩⟩, ⟨.polynomial 41, [53, 12, 20], ⟨127, true, (352387/1000000)⟩⟩, ⟨.polynomial 33, [47, 44, 17], ⟨359, true, (170411/500000)⟩⟩, ⟨.polynomial 34, [12, 11, 38], ⟨468, true, (67169/200000)⟩⟩, ⟨.polynomial 4, [3, 42, 55, 50, 30], ⟨139, true, (109867/500000)⟩⟩, ⟨.polynomial 35, [51, 61, 49, 7, 21, 62, 35], ⟨156, true, (35561/250000)⟩⟩, ⟨.polynomial 36, [67, 58, 22, 70, 65, 5, 32], ⟨36, true, (142857/1000000)⟩⟩, ⟨.polynomial 12, [56, 5, 48, 13, 53, 60, 31], ⟨257, true, (12647/100000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (12647/100000)⟩, ⟨36, true, (142857/1000000)⟩, ⟨156, true, (35561/250000)⟩, ⟨139, true, (109867/500000)⟩, ⟨468, true, (67169/200000)⟩, ⟨359, true, (170411/500000)⟩, ⟨127, true, (352387/1000000)⟩, ⟨123, true, (176723/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 14, [25, 5, 9, 57, 11, 53, 40], ⟨479, true, (63749/500000)⟩⟩, ⟨.polynomial 15, [63, 54, 7, 58, 62, 55, 36], ⟨147, true, (191589/1000000)⟩⟩, ⟨.polynomial 38, [75, 23, 14, 69, 72, 26, 40], ⟨256, true, (88637/500000)⟩⟩, ⟨.polynomial 23, [17, 3, 56], ⟨235, true, (71927/200000)⟩⟩, ⟨.polynomial 40, [60, 54, 3], ⟨349, true, (156749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 63, 69, 76, 74, 1, 10], ⟨356, true, (191083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [48, 64, 70, 77, 19, 20, 56], ⟨367, true, (57319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [48, 63, 32, 20, 17, 12, 54], ⟨579, true, (15483/100000)⟩⟩]
def state32 : List Endpoint := [⟨579, true, (15483/100000)⟩, ⟨367, true, (57319/500000)⟩, ⟨356, true, (191083/500000)⟩, ⟨349, true, (156749/500000)⟩, ⟨235, true, (71927/200000)⟩, ⟨256, true, (88637/500000)⟩, ⟨147, true, (191589/1000000)⟩, ⟨479, true, (63749/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 60, 74, 9, 19, 3, 39], ⟨469, true, (84883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 61, 75, 10, 19, 14, 55], ⟨569, true, (10273/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 62, 76, 11, 19, 60, 28], ⟨679, true, (138161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 13, 77, 78, 84, 7, 18], ⟨236, true, (83731/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 14, 78, 79, 27, 12, 18], ⟨267, true, (159587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 69, 74, 27, 10, 7, 35], ⟨567, true, (173347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [50, 70, 75, 28, 73, 17, 45], ⟨179, true, (145179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 68, 15, 29, 86, 16, 82], ⟨67, true, (101379/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (101379/1000000)⟩, ⟨179, true, (145179/1000000)⟩, ⟨567, true, (173347/1000000)⟩, ⟨267, true, (159587/1000000)⟩, ⟨236, true, (83731/500000)⟩, ⟨679, true, (138161/1000000)⟩, ⟨569, true, (10273/62500)⟩, ⟨469, true, (84883/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [49, 60, 74, 76, 77, 14, 15], ⟨467, true, (119011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 3, 10, 70, 72, 65, 21], ⟨478, true, (61923/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [46, 61, 0, 1, 26, 6, 81], ⟨237, true, (140173/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [48, 62, 64, 5, 88, 20, 87], ⟨37, true, (77917/500000)⟩⟩, ⟨.polynomial 26, [27, 53], ⟨239, true, (265391/1000000)⟩⟩, ⟨.polynomial 27, [47, 85, 12], ⟨49, true, (179637/500000)⟩⟩, ⟨.polynomial 28, [89, 86, 12], ⟨59, true, (10949/31250)⟩⟩, ⟨.polynomial 29, [7, 87, 12], ⟨79, true, (16627/50000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (16627/50000)⟩, ⟨59, true, (10949/31250)⟩, ⟨49, true, (179637/500000)⟩, ⟨239, true, (265391/1000000)⟩, ⟨37, true, (77917/500000)⟩, ⟨237, true, (140173/1000000)⟩, ⟨478, true, (61923/500000)⟩, ⟨467, true, (119011/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨79, true, (16627/50000)⟩, ⟨59, true, (10949/31250)⟩, ⟨49, true, (179637/500000)⟩, ⟨239, true, (265391/1000000)⟩, ⟨37, true, (77917/500000)⟩, ⟨237, true, (140173/1000000)⟩, ⟨478, true, (61923/500000)⟩, ⟨467, true, (119011/1000000)⟩, ⟨179, true, (145179/1000000)⟩, ⟨267, true, (159587/1000000)⟩, ⟨236, true, (83731/500000)⟩, ⟨569, true, (10273/62500)⟩, ⟨579, true, (15483/100000)⟩, ⟨356, true, (191083/500000)⟩, ⟨27, true, (2063/15625)⟩, ⟨456, true, (2054/15625)⟩, ⟨47, true, (108987/1000000)⟩, ⟨46, true, (24127/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 18, 39, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [5, 52, 47], ⟨234, true, (326173/1000000)⟩⟩, ⟨.polynomial 31, [11, 52, 44], ⟨123, true, (176731/500000)⟩⟩, ⟨.polynomial 41, [53, 11, 20], ⟨127, true, (352419/1000000)⟩⟩, ⟨.polynomial 33, [47, 44, 15], ⟨359, true, (34083/100000)⟩⟩, ⟨.polynomial 34, [11, 10, 38], ⟨468, true, (335857/1000000)⟩⟩, ⟨.polynomial 35, [50, 60, 48, 6, 18, 61, 34], ⟨156, true, (142249/1000000)⟩⟩, ⟨.polynomial 36, [66, 57, 19, 69, 64, 4, 31], ⟨36, true, (71431/500000)⟩⟩, ⟨.polynomial 12, [55, 4, 47, 12, 52, 59, 30], ⟨257, true, (31619/250000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (31619/250000)⟩, ⟨36, true, (71431/500000)⟩, ⟨156, true, (142249/1000000)⟩, ⟨468, true, (335857/1000000)⟩, ⟨359, true, (34083/100000)⟩, ⟨127, true, (352419/1000000)⟩, ⟨123, true, (176731/500000)⟩, ⟨234, true, (326173/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [24, 4, 8, 56, 10, 52, 39], ⟨479, true, (63751/500000)⟩⟩, ⟨.polynomial 15, [62, 53, 6, 57, 61, 54, 35], ⟨147, true, (95797/500000)⟩⟩, ⟨.polynomial 38, [74, 21, 13, 68, 71, 23, 39], ⟨256, true, (177289/1000000)⟩⟩, ⟨.polynomial 42, [71, 45, 69, 53, 4, 47, 32], ⟨78, true, (97557/1000000)⟩⟩, ⟨.polynomial 23, [17, 4, 56], ⟨235, true, (359649/1000000)⟩⟩, ⟨.polynomial 40, [60, 54, 4], ⟨349, true, (156751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 63, 69, 76, 74, 1, 10], ⟨356, true, (191087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [48, 64, 70, 77, 19, 20, 56], ⟨367, true, (1433/12500)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (1433/12500)⟩, ⟨356, true, (191087/500000)⟩, ⟨349, true, (156751/500000)⟩, ⟨235, true, (359649/1000000)⟩, ⟨78, true, (97557/1000000)⟩, ⟨256, true, (177289/1000000)⟩, ⟨147, true, (95797/500000)⟩, ⟨479, true, (63751/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [48, 63, 32, 20, 17, 12, 54], ⟨579, true, (9677/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 60, 74, 10, 19, 3, 39], ⟨469, true, (169767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 61, 75, 11, 19, 14, 55], ⟨569, true, (164371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 62, 76, 12, 19, 60, 27], ⟨679, true, (34541/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 14, 77, 78, 84, 7, 18], ⟨236, true, (83733/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 15, 78, 79, 35, 13, 18], ⟨267, true, (39899/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 69, 74, 27, 11, 7, 37], ⟨567, true, (3467/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [49, 67, 15, 28, 85, 16, 81], ⟨67, true, (101381/1000000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (101381/1000000)⟩, ⟨567, true, (3467/20000)⟩, ⟨267, true, (39899/250000)⟩, ⟨236, true, (83733/500000)⟩, ⟨679, true, (34541/250000)⟩, ⟨569, true, (164371/1000000)⟩, ⟨469, true, (169767/1000000)⟩, ⟨579, true, (9677/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨67, true, (101381/1000000)⟩, ⟨567, true, (3467/20000)⟩, ⟨267, true, (39899/250000)⟩, ⟨236, true, (83733/500000)⟩, ⟨679, true, (34541/250000)⟩, ⟨569, true, (164371/1000000)⟩, ⟨469, true, (169767/1000000)⟩, ⟨579, true, (9677/62500)⟩, ⟨367, true, (1433/12500)⟩, ⟨356, true, (191087/500000)⟩, ⟨78, true, (97557/1000000)⟩, ⟨147, true, (95797/500000)⟩, ⟨479, true, (63751/500000)⟩, ⟨36, true, (71431/500000)⟩, ⟨468, true, (335857/1000000)⟩, ⟨123, true, (176731/500000)⟩, ⟨234, true, (326173/1000000)⟩, ⟨456, true, (2054/15625)⟩, ⟨47, true, (108987/1000000)⟩, ⟨46, true, (24127/250000)⟩, ⟨167, true, (12479/125000)⟩, ⟨468, false, (655163/1000000)⟩, ⟨568, false, (180953/250000)⟩, ⟨356, false, (732163/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨39, false, (413424100399/500000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (532181/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 19, 22, 23, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 88] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [25, 32, 43, 45, 46, 11, 12], ⟨467, true, (119013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 2, 9, 39, 41, 36, 15], ⟨478, true, (123847/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [23, 33, 0, 1, 18, 5, 50], ⟨237, true, (5607/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [25, 34, 36, 4, 55, 16, 54], ⟨37, true, (31167/200000)⟩⟩, ⟨.polynomial 26, [19, 29], ⟨239, true, (265403/1000000)⟩⟩, ⟨.polynomial 27, [24, 54, 11], ⟨49, true, (14371/40000)⟩⟩, ⟨.polynomial 28, [56, 55, 11], ⟨59, true, (350371/1000000)⟩⟩, ⟨.polynomial 29, [7, 56, 11], ⟨79, true, (66509/200000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (66509/200000)⟩, ⟨59, true, (350371/1000000)⟩, ⟨49, true, (14371/40000)⟩, ⟨239, true, (265403/1000000)⟩, ⟨37, true, (31167/200000)⟩, ⟨237, true, (5607/40000)⟩, ⟨478, true, (123847/1000000)⟩, ⟨467, true, (119013/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [53, 10, 28], ⟨127, true, (88107/250000)⟩⟩, ⟨.polynomial 33, [47, 46, 16], ⟨359, true, (10651/31250)⟩⟩, ⟨.polynomial 34, [9, 8, 41], ⟨468, true, (16793/50000)⟩⟩, ⟨.polynomial 12, [53, 2, 47, 8, 50, 57, 35], ⟨257, true, (126477/1000000)⟩⟩, ⟨.polynomial 14, [30, 2, 4, 54, 6, 50, 41], ⟨479, true, (127503/1000000)⟩⟩, ⟨.polynomial 15, [60, 51, 4, 55, 59, 52, 39], ⟨147, true, (47899/250000)⟩⟩, ⟨.polynomial 38, [69, 19, 9, 64, 67, 23, 42], ⟨256, true, (88647/500000)⟩⟩, ⟨.polynomial 23, [12, 3, 53], ⟨235, true, (89913/250000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (89913/250000)⟩, ⟨256, true, (88647/500000)⟩, ⟨147, true, (47899/250000)⟩, ⟨479, true, (127503/1000000)⟩, ⟨257, true, (126477/1000000)⟩, ⟨468, true, (16793/50000)⟩, ⟨359, true, (10651/31250)⟩, ⟨127, true, (88107/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨235, true, (89913/250000)⟩, ⟨256, true, (88647/500000)⟩, ⟨147, true, (47899/250000)⟩, ⟨479, true, (127503/1000000)⟩, ⟨468, true, (16793/50000)⟩, ⟨359, true, (10651/31250)⟩, ⟨59, true, (350371/1000000)⟩, ⟨37, true, (31167/200000)⟩, ⟨237, true, (5607/40000)⟩, ⟨78, true, (97557/1000000)⟩, ⟨456, true, (2054/15625)⟩, ⟨356, false, (732163/1000000)⟩, ⟨129, false, (9516458163/20000000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨29, false, (9455115459/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨35, true, (532181/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 9, 12, 13, 26, 33, 39, 41, 43, 46, 47, 48, 50, 51, 53, 54, 56, 57, 59, 60, 61, 62, 65, 68, 70] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [14, 23, 27, 29, 28, 0, 5], ⟨356, true, (11943/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [15, 24, 28, 30, 8, 9, 20], ⟨367, true, (114641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [15, 24, 28, 10, 3, 1, 12], ⟨567, true, (173351/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [15, 19, 26, 28, 29, 5, 6], ⟨467, true, (59507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [15, 1, 2, 24, 25, 22, 8], ⟨478, true, (15481/125000)⟩⟩, ⟨.polynomial 34, [1, 0, 20], ⟨468, true, (167931/500000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (167931/500000)⟩, ⟨478, true, (15481/125000)⟩, ⟨467, true, (59507/500000)⟩, ⟨567, true, (173351/1000000)⟩, ⟨367, true, (114641/1000000)⟩, ⟨356, true, (11943/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-350371/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-167931/500000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-97557/1000000),[])]
def factor6 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (350371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((350371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨468, true, (167931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((167931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (97557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((97557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123597/1000000),(463191/1000000)), ((61889/500000),(93861/200000)), ((133177/250000),(876221/1000000)), ((105977/200000),(874887/1000000)), ((133177/250000),(876221/1000000)), ((565747/1000000),(874887/1000000)), ((61889/500000),(95227/250000)), ((176769/500000),(16129/25000)), ((28223/62500),(783221/1000000)), ((110577/500000),(552301/1000000)), ((352511/500000),1), ((123597/1000000),(491581/1000000)), ((66463/500000),(476439/1000000)), ((368881/500000),1)]

def box0 : Box := [((123597/1000000),(463191/1000000)), ((61889/500000),(93861/200000)), ((532181/1000000),(876221/1000000)), ((105977/200000),(874887/1000000)), ((133169/250000),(876221/1000000)), ((565747/1000000),(874887/1000000)), ((61889/500000),(1191/3125)), ((176769/500000),(16129/25000)), ((28223/62500),(783221/1000000)), ((110577/500000),(110473/200000)), ((70457/100000),1), ((123597/1000000),(491581/1000000)), ((66463/500000),(476439/1000000)), ((368881/500000),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(133169/250000)⟩, ⟨0,12,false,(476439/1000000)⟩, ⟨1,12,true,(66463/500000)⟩, ⟨2,10,true,(70457/100000)⟩, ⟨3,13,true,(368881/500000)⟩, ⟨4,11,false,(491581/1000000)⟩, ⟨5,9,true,(110577/500000)⟩, ⟨6,8,true,(28223/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,9,false,(552301/1000000)⟩, ⟨7,6,false,(95227/250000)⟩, ⟨8,2,true,(133169/250000)⟩, ⟨0,4,true,(133177/250000)⟩, ⟨2,10,true,(140999/200000)⟩, ⟨8,2,true,(133177/250000)⟩, ⟨2,10,true,(352511/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  exact coordinate_bounds p hbox hs hstate40


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmpp
