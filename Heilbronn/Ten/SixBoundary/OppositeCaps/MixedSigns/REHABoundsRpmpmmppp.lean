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

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmppp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (485825527/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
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
    cap_seed hs (3,5,6) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (485825527/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-485825527/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 66, 64], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [71, 34, 69, 39, 3], ⟨37, true, (99877/1000000)⟩⟩, ⟨.polynomial 2, [57, 38, 52, 45, 15], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 3, [43, 25, 39, 28, 2], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 4, [64, 70, 40, 80, 54, 74, 21], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 5, [60, 71, 2, 81, 55, 72, 22], ⟨246, true, (141997/1000000)⟩⟩, ⟨.polynomial 6, [42, 71, 28, 76, 2, 72, 23], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 7, [77, 61, 45, 84, 5, 63, 22], ⟨57, true, (12539/100000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (12539/100000)⟩, ⟨369, true, (65583/500000)⟩, ⟨246, true, (141997/1000000)⟩, ⟨236, true, (69211/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨146, true, (76277/500000)⟩, ⟨37, true, (99877/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 60, 41, 64, 45, 62, 23], ⟨579, true, (107251/1000000)⟩⟩, ⟨.polynomial 9, [53, 58, 41, 68, 49, 63, 14], ⟨257, true, (54309/500000)⟩⟩, ⟨.polynomial 10, [80, 57, 49, 81, 76, 67, 16], ⟨36, true, (2099/15625)⟩⟩, ⟨.polynomial 11, [51, 58, 47, 62, 50, 59, 23], ⟨156, true, (2099/15625)⟩⟩, ⟨.polynomial 12, [89, 50, 66, 82, 85, 56, 26], ⟨47, true, (51061/500000)⟩⟩, ⟨.polynomial 13, [68, 51, 62, 57, 67, 53, 27], ⟨147, true, (178931/1000000)⟩⟩, ⟨.polynomial 14, [68, 51, 59, 58, 66, 52, 28], ⟨479, true, (118317/1000000)⟩⟩, ⟨.polynomial 15, [91, 51, 81, 75, 89, 55, 34], ⟨256, true, (69211/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (69211/500000)⟩, ⟨479, true, (118317/1000000)⟩, ⟨147, true, (178931/1000000)⟩, ⟨47, true, (51061/500000)⟩, ⟨156, true, (2099/15625)⟩, ⟨36, true, (2099/15625)⟩, ⟨257, true, (54309/500000)⟩, ⟨579, true, (107251/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 12, 63, 59, 68, 52, 29], ⟨469, true, (145007/1000000)⟩⟩, ⟨.polynomial 17, [1, 13, 64, 57, 68, 53, 30], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 18, [88, 39, 84, 52, 7, 41, 21], ⟨78, true, (11687/125000)⟩⟩, ⟨.polynomial 19, [8, 83, 55], ⟨13, true, (20021/62500)⟩⟩, ⟨.polynomial 20, [7, 1, 46], ⟨48, true, (144309/500000)⟩⟩, ⟨.polynomial 21, [87, 83, 3], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 22, [81, 12, 60], ⟨235, true, (147309/500000)⟩⟩, ⟨.polynomial 23, [18, 70, 16], ⟨239, true, (90647/250000)⟩⟩]
def state2 : List Endpoint := [⟨239, true, (90647/250000)⟩, ⟨235, true, (147309/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨48, true, (144309/500000)⟩, ⟨13, true, (20021/62500)⟩, ⟨78, true, (11687/125000)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (145007/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 71, 7], ⟨249, true, (95001/250000)⟩⟩, ⟨.polynomial 25, [9, 72, 7], ⟨259, true, (92749/250000)⟩⟩, ⟨.polynomial 26, [68, 59, 11], ⟨349, true, (304317/1000000)⟩⟩, ⟨.polynomial 27, [65, 60, 18], ⟨359, true, (293251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 66, 20, 26, 7, 69, 58], ⟨478, true, (22751/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 65, 93, 18, 96, 73, 61], ⟨456, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 66, 94, 19, 8, 2, 55], ⟨569, true, (153989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [49, 2, 12, 18, 109, 92, 89], ⟨237, true, (58047/500000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (58047/500000)⟩, ⟨569, true, (153989/1000000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨478, true, (22751/200000)⟩, ⟨359, true, (293251/1000000)⟩, ⟨349, true, (304317/1000000)⟩, ⟨259, true, (92749/250000)⟩, ⟨249, true, (95001/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [49, 20, 96, 98, 109, 88, 87], ⟨246, true, (45299/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [50, 21, 97, 99, 106, 23, 82], ⟨267, true, (12141/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [50, 3, 96, 100, 112, 11, 10], ⟨236, true, (79699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 77, 89, 3, 111, 105, 102], ⟨57, true, (11197/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [51, 78, 90, 4, 10, 8, 65], ⟨579, true, (16039/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [51, 75, 27, 5, 90, 78, 67], ⟨478, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 76, 28, 6, 86, 34, 63], ⟨179, true, (12151/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 75, 89, 4, 14, 12, 67], ⟨469, true, (163219/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (163219/1000000)⟩, ⟨179, true, (12151/125000)⟩, ⟨478, true, (28993/250000)⟩, ⟨579, true, (16039/100000)⟩, ⟨57, true, (11197/50000)⟩, ⟨236, true, (79699/500000)⟩, ⟨267, true, (12141/100000)⟩, ⟨246, true, (45299/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (163219/1000000)⟩, ⟨179, true, (12151/125000)⟩, ⟨478, true, (28993/250000)⟩, ⟨579, true, (16039/100000)⟩, ⟨57, true, (11197/50000)⟩, ⟨236, true, (79699/500000)⟩, ⟨267, true, (12141/100000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨359, true, (293251/1000000)⟩, ⟨259, true, (92749/250000)⟩, ⟨13, true, (20021/62500)⟩, ⟨256, true, (69211/500000)⟩, ⟨479, true, (118317/1000000)⟩, ⟨147, true, (178931/1000000)⟩, ⟨156, true, (2099/15625)⟩, ⟨36, true, (2099/15625)⟩, ⟨369, true, (65583/500000)⟩, ⟨146, true, (76277/500000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 20, 24, 25, 26, 28, 29, 33, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 94, 95, 96, 98, 101, 102, 103, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [31, 51, 62, 5, 10, 9, 42], ⟨569, true, (16039/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [32, 52, 63, 6, 59, 49, 2], ⟨679, true, (4809/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [32, 19, 62, 7, 79, 13, 71], ⟨16, true, (121077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [33, 20, 63, 8, 36, 25], ⟨346, false, (695297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [34, 21, 64, 9, 36, 25], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [33, 7, 64, 68, 17, 13, 46], ⟨567, true, (76463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [33, 6, 66, 13, 34, 26], ⟨468, false, (154001/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,8, false⟩, [34, 7, 67, 14, 32, 52, 26], ⟨568, false, (694333/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, false, (694333/1000000)⟩, ⟨468, false, (154001/250000)⟩, ⟨567, true, (76463/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨346, false, (695297/1000000)⟩, ⟨16, true, (121077/1000000)⟩, ⟨679, true, (4809/40000)⟩, ⟨569, true, (16039/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [34, 23, 70, 20, 71, 54, 22], ⟨467, true, (53697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 22, 57, 64, 60, 27, 48], ⟨167, true, (49851/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [5, 4, 60, 62, 64, 55, 53], ⟨478, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 49, 0, 2, 90, 87, 86], ⟨27, true, (52589/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 50, 1, 3, 79, 17, 78], ⟨237, true, (13393/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [5, 51, 53, 7, 86, 29, 85], ⟨37, true, (4907/31250)⟩⟩, ⟨.polynomial 0, [49, 84, 11], ⟨156, false, (445913/1000000)⟩⟩, ⟨.polynomial 28, [85, 83, 14], ⟨59, true, (34639/100000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (34639/100000)⟩, ⟨156, false, (445913/1000000)⟩, ⟨37, true, (4907/31250)⟩, ⟨237, true, (13393/100000)⟩, ⟨27, true, (52589/500000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨167, true, (49851/500000)⟩, ⟨467, true, (53697/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [3, 79, 71], ⟨234, true, (31993/100000)⟩⟩, ⟨.polynomial 30, [22, 79, 68], ⟨123, true, (172699/500000)⟩⟩, ⟨.polynomial 31, [23, 78, 35], ⟨239, true, (95891/250000)⟩⟩, ⟨.polynomial 32, [26, 79, 19], ⟨249, true, (241357/500000)⟩⟩, ⟨.polynomial 33, [32, 80, 19], ⟨259, true, (97953/250000)⟩⟩, ⟨.polynomial 34, [83, 27, 11], ⟨127, true, (4908/15625)⟩⟩, ⟨.polynomial 35, [28, 82, 20], ⟨279, true, (66927/200000)⟩⟩, ⟨.polynomial 36, [78, 73, 14], ⟨346, true, (146697/500000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (146697/500000)⟩, ⟨279, true, (66927/200000)⟩, ⟨127, true, (4908/15625)⟩, ⟨259, true, (97953/250000)⟩, ⟨249, true, (241357/500000)⟩, ⟨239, true, (95891/250000)⟩, ⟨123, true, (172699/500000)⟩, ⟨234, true, (31993/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [76, 74, 18], ⟨356, true, (169463/500000)⟩⟩, ⟨.polynomial 38, [77, 73, 28], ⟨359, true, (34639/100000)⟩⟩, ⟨.polynomial 39, [17, 15, 64], ⟨468, true, (319603/1000000)⟩⟩, ⟨.polynomial 40, [21, 67, 65], ⟨568, true, (169463/500000)⟩⟩, ⟨.polynomial 3, [81, 67, 79, 70, 13], ⟨139, true, (16233/125000)⟩⟩, ⟨.polynomial 41, [46, 107, 89, 102, 10, 99, 63], ⟨236, true, (102/625)⟩⟩, ⟨.polynomial 6, [81, 14, 69, 103, 1, 100, 65], ⟨369, true, (70873/500000)⟩⟩, ⟨.polynomial 9, [88, 9, 78, 18, 84, 94, 54], ⟨257, true, (119333/1000000)⟩⟩]
def state8 : List Endpoint := [⟨257, true, (119333/1000000)⟩, ⟨369, true, (70873/500000)⟩, ⟨236, true, (102/625)⟩, ⟨139, true, (16233/125000)⟩, ⟨568, true, (169463/500000)⟩, ⟨468, true, (319603/1000000)⟩, ⟨359, true, (34639/100000)⟩, ⟨356, true, (169463/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [105, 92, 7, 106, 102, 13, 56], ⟨36, true, (154651/1000000)⟩⟩, ⟨.polynomial 42, [89, 93, 84, 13, 9, 94, 63], ⟨146, true, (161817/1000000)⟩⟩, ⟨.polynomial 11, [87, 94, 85, 13, 9, 95, 64], ⟨156, true, (15567/100000)⟩⟩, ⟨.polynomial 13, [99, 87, 13, 92, 98, 88, 67], ⟨147, true, (18469/100000)⟩⟩, ⟨.polynomial 14, [99, 10, 13, 93, 16, 88, 68], ⟨479, true, (19661/125000)⟩⟩, ⟨.polynomial 15, [115, 88, 107, 19, 113, 90, 73], ⟨256, true, (147779/1000000)⟩⟩, ⟨.polynomial 16, [45, 9, 98, 94, 18, 89, 69], ⟨469, true, (187843/1000000)⟩⟩, ⟨.polynomial 43, [22, 77, 46, 88, 9, 28, 35], ⟨278, true, (25267/250000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (25267/250000)⟩, ⟨469, true, (187843/1000000)⟩, ⟨256, true, (147779/1000000)⟩, ⟨479, true, (19661/125000)⟩, ⟨147, true, (18469/100000)⟩, ⟨156, true, (15567/100000)⟩, ⟨146, true, (161817/1000000)⟩, ⟨36, true, (154651/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨278, true, (25267/250000)⟩, ⟨469, true, (187843/1000000)⟩, ⟨256, true, (147779/1000000)⟩, ⟨479, true, (19661/125000)⟩, ⟨147, true, (18469/100000)⟩, ⟨156, true, (15567/100000)⟩, ⟨146, true, (161817/1000000)⟩, ⟨36, true, (154651/1000000)⟩, ⟨257, true, (119333/1000000)⟩, ⟨369, true, (70873/500000)⟩, ⟨236, true, (102/625)⟩, ⟨139, true, (16233/125000)⟩, ⟨568, true, (169463/500000)⟩, ⟨468, true, (319603/1000000)⟩, ⟨359, true, (34639/100000)⟩, ⟨279, true, (66927/200000)⟩, ⟨234, true, (31993/100000)⟩, ⟨59, true, (34639/100000)⟩, ⟨37, true, (4907/31250)⟩, ⟨237, true, (13393/100000)⟩, ⟨27, true, (52589/500000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨16, true, (121077/1000000)⟩, ⟨569, true, (16039/100000)⟩, ⟨57, true, (11197/50000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 23, 24, 26, 27, 28, 29, 32, 35, 37, 39, 44, 47, 48, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 44, [73, 24, 5], ⟨15, true, (369747/1000000)⟩⟩, ⟨.polynomial 22, [20, 9, 59], ⟨235, true, (346263/1000000)⟩⟩, ⟨.polynomial 45, [12, 68, 59], ⟨123, true, (873/2500)⟩⟩, ⟨.polynomial 24, [30, 67, 4], ⟨249, true, (253669/500000)⟩⟩, ⟨.polynomial 46, [71, 4, 25], ⟨248, true, (313277/1000000)⟩⟩, ⟨.polynomial 25, [7, 69, 30], ⟨259, true, (401169/1000000)⟩⟩, ⟨.polynomial 47, [5], ⟨13, true, (369747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 65, 33, 25, 79, 18, 56], ⟨179, true, (51209/500000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (51209/500000)⟩, ⟨13, true, (369747/1000000)⟩, ⟨259, true, (401169/1000000)⟩, ⟨248, true, (313277/1000000)⟩, ⟨249, true, (253669/500000)⟩, ⟨123, true, (873/2500)⟩, ⟨235, true, (346263/1000000)⟩, ⟨15, true, (369747/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [52, 65, 32, 15, 25, 22, 57], ⟨569, true, (17519/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [52, 14, 33, 82, 92, 7, 6], ⟨236, true, (175563/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [52, 1, 81, 83, 30, 18, 25], ⟨267, true, (27901/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [52, 72, 78, 30, 92, 87, 85], ⟨57, true, (55989/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [53, 73, 79, 31, 6, 26, 62], ⟨579, true, (17213/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [53, 71, 21, 32, 8, 73, 64], ⟨478, true, (24041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 71, 80, 4, 29, 68, 6], ⟨679, true, (64777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 24, 79, 5, 95, 8, 87], ⟨16, true, (6359/50000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (6359/50000)⟩, ⟨679, true, (64777/500000)⟩, ⟨478, true, (24041/200000)⟩, ⟨579, true, (17213/100000)⟩, ⟨57, true, (55989/250000)⟩, ⟨267, true, (27901/200000)⟩, ⟨236, true, (175563/1000000)⟩, ⟨569, true, (17519/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [54, 25, 80, 6, 57, 47], ⟨346, false, (4331/6250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [53, 3, 17, 84, 19, 45, 29], ⟨567, true, (40781/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [53, 19, 82, 45, 54, 47], ⟨468, false, (61497/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [53, 24, 85, 21, 86, 71, 23], ⟨467, true, (109397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 23, 74, 81, 77, 26, 67], ⟨167, true, (20149/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [44, 3, 77, 79, 81, 72, 34], ⟨478, true, (12493/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [3, 68, 0, 2, 104, 101, 100], ⟨27, true, (105199/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 69, 1, 3, 39, 13, 93], ⟨237, true, (14409/100000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (14409/100000)⟩, ⟨27, true, (105199/1000000)⟩, ⟨478, true, (12493/100000)⟩, ⟨167, true, (20149/200000)⟩, ⟨467, true, (109397/1000000)⟩, ⟨468, false, (61497/100000)⟩, ⟨567, true, (40781/250000)⟩, ⟨346, false, (4331/6250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 70, 72, 6, 100, 31, 99], ⟨37, true, (31949/200000)⟩⟩, ⟨.polynomial 0, [68, 98, 9], ⟨156, false, (43981/100000)⟩⟩, ⟨.polynomial 28, [99, 97, 17], ⟨59, true, (36119/100000)⟩⟩, ⟨.polynomial 29, [3, 94, 88], ⟨234, true, (33009/100000)⟩⟩, ⟨.polynomial 30, [18, 94, 85], ⟨123, true, (361563/1000000)⟩⟩, ⟨.polynomial 31, [19, 93, 38], ⟨239, true, (410309/1000000)⟩⟩, ⟨.polynomial 33, [32, 94, 21], ⟨259, true, (415969/1000000)⟩⟩, ⟨.polynomial 34, [97, 20, 10], ⟨127, true, (1333/4000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (1333/4000)⟩, ⟨259, true, (415969/1000000)⟩, ⟨239, true, (410309/1000000)⟩, ⟨123, true, (361563/1000000)⟩, ⟨234, true, (33009/100000)⟩, ⟨59, true, (36119/100000)⟩, ⟨156, false, (43981/100000)⟩, ⟨37, true, (31949/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨127, true, (1333/4000)⟩, ⟨259, true, (415969/1000000)⟩, ⟨239, true, (410309/1000000)⟩, ⟨123, true, (361563/1000000)⟩, ⟨234, true, (33009/100000)⟩, ⟨59, true, (36119/100000)⟩, ⟨156, false, (43981/100000)⟩, ⟨37, true, (31949/200000)⟩, ⟨237, true, (14409/100000)⟩, ⟨27, true, (105199/1000000)⟩, ⟨478, true, (12493/100000)⟩, ⟨467, true, (109397/1000000)⟩, ⟨567, true, (40781/250000)⟩, ⟨346, false, (4331/6250)⟩, ⟨16, true, (6359/50000)⟩, ⟨679, true, (64777/500000)⟩, ⟨579, true, (17213/100000)⟩, ⟨57, true, (55989/250000)⟩, ⟨267, true, (27901/200000)⟩, ⟨236, true, (175563/1000000)⟩, ⟨569, true, (17519/100000)⟩, ⟨249, true, (253669/500000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 28, 54, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [18, 61, 15], ⟨279, true, (362059/1000000)⟩⟩, ⟨.polynomial 36, [59, 54, 12], ⟨346, true, (295397/1000000)⟩⟩, ⟨.polynomial 37, [57, 55, 14], ⟨356, true, (87281/250000)⟩⟩, ⟨.polynomial 38, [58, 54, 19], ⟨359, true, (35813/100000)⟩⟩, ⟨.polynomial 39, [15, 14, 47], ⟨468, true, (327327/1000000)⟩⟩, ⟨.polynomial 40, [17, 50, 48], ⟨568, true, (87281/250000)⟩⟩, ⟨.polynomial 48, [9, 63, 73, 65, 44], ⟨138, true, (25241/200000)⟩⟩, ⟨.polynomial 3, [63, 51, 61, 53, 13], ⟨139, true, (65833/500000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (65833/500000)⟩, ⟨138, true, (25241/200000)⟩, ⟨568, true, (87281/250000)⟩, ⟨468, true, (327327/1000000)⟩, ⟨359, true, (35813/100000)⟩, ⟨356, true, (87281/250000)⟩, ⟨346, true, (295397/1000000)⟩, ⟨279, true, (362059/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [62, 13, 52, 81, 0, 78, 48], ⟨369, true, (28817/200000)⟩⟩, ⟨.polynomial 9, [69, 9, 59, 17, 65, 73, 38], ⟨257, true, (61731/500000)⟩⟩, ⟨.polynomial 10, [83, 71, 7, 84, 80, 12, 40], ⟨36, true, (79607/500000)⟩⟩, ⟨.polynomial 42, [70, 72, 65, 32, 9, 73, 46], ⟨146, true, (82553/500000)⟩⟩, ⟨.polynomial 11, [68, 73, 66, 13, 9, 74, 47], ⟨156, true, (159913/1000000)⟩⟩, ⟨.polynomial 12, [92, 68, 77, 86, 22, 73, 50], ⟨47, true, (104123/1000000)⟩⟩, ⟨.polynomial 13, [79, 69, 14, 74, 78, 70, 51], ⟨147, true, (187829/1000000)⟩⟩, ⟨.polynomial 15, [93, 69, 85, 18, 91, 71, 56], ⟨256, true, (150057/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (150057/1000000)⟩, ⟨147, true, (187829/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨156, true, (159913/1000000)⟩, ⟨146, true, (82553/500000)⟩, ⟨36, true, (79607/500000)⟩, ⟨257, true, (61731/500000)⟩, ⟨369, true, (28817/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [40, 8, 77, 75, 37, 70, 52], ⟨469, true, (191931/1000000)⟩⟩, ⟨.polynomial 43, [21, 60, 41, 69, 36, 27, 30], ⟨278, true, (26587/250000)⟩⟩, ⟨.polynomial 44, [88, 32, 5], ⟨15, true, (380093/1000000)⟩⟩, ⟨.polynomial 22, [27, 9, 74], ⟨235, true, (45069/125000)⟩⟩, ⟨.polynomial 24, [44, 81, 3], ⟨249, true, (255713/500000)⟩⟩, ⟨.polynomial 25, [5, 82, 41], ⟨259, true, (418247/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨13, true, (380093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 78, 40, 30, 92, 15, 69], ⟨179, true, (102879/1000000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (102879/1000000)⟩, ⟨13, true, (380093/1000000)⟩, ⟨259, true, (418247/1000000)⟩, ⟨249, true, (255713/500000)⟩, ⟨235, true, (45069/125000)⟩, ⟨15, true, (380093/1000000)⟩, ⟨278, true, (26587/250000)⟩, ⟨469, true, (191931/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [65, 78, 38, 13, 29, 20, 70], ⟨569, true, (181881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 12, 39, 95, 105, 5, 28], ⟨236, true, (114/625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [65, 1, 94, 96, 35, 16, 25], ⟨267, true, (71983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 85, 91, 35, 105, 100, 98], ⟨57, true, (44793/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [66, 86, 92, 36, 6, 24, 75], ⟨579, true, (17619/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 83, 92, 3, 28, 80, 5], ⟨679, true, (133643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 21, 91, 4, 107, 7, 99], ⟨16, true, (64229/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [66, 22, 92, 5, 69, 59], ⟨346, false, (692443/1000000)⟩⟩]
def state17 : List Endpoint := [⟨346, false, (692443/1000000)⟩, ⟨16, true, (64229/500000)⟩, ⟨679, true, (133643/1000000)⟩, ⟨579, true, (17619/100000)⟩, ⟨57, true, (44793/200000)⟩, ⟨267, true, (71983/500000)⟩, ⟨236, true, (114/625)⟩, ⟨569, true, (181881/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 20, 95, 56, 99, 89, 25], ⟨368, true, (5079/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [66, 43, 15, 97, 17, 58, 27], ⟨567, true, (33023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [66, 17, 95, 58, 67, 60], ⟨468, false, (307399/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 22, 98, 19, 99, 84, 20], ⟨467, true, (5511/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [59, 2, 89, 91, 93, 84, 31], ⟨478, true, (126019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [64, 8, 88, 92, 91, 24, 81], ⟨167, true, (6329/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [3, 81, 1, 2, 117, 114, 113], ⟨27, true, (52601/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 82, 2, 3, 43, 13, 106], ⟨237, true, (147189/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (147189/1000000)⟩, ⟨27, true, (52601/500000)⟩, ⟨167, true, (6329/62500)⟩, ⟨478, true, (126019/1000000)⟩, ⟨467, true, (5511/50000)⟩, ⟨468, false, (307399/500000)⟩, ⟨567, true, (33023/200000)⟩, ⟨368, true, (5079/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨237, true, (147189/1000000)⟩, ⟨27, true, (52601/500000)⟩, ⟨167, true, (6329/62500)⟩, ⟨478, true, (126019/1000000)⟩, ⟨467, true, (5511/50000)⟩, ⟨567, true, (33023/200000)⟩, ⟨368, true, (5079/50000)⟩, ⟨346, false, (692443/1000000)⟩, ⟨16, true, (64229/500000)⟩, ⟨679, true, (133643/1000000)⟩, ⟨579, true, (17619/100000)⟩, ⟨57, true, (44793/200000)⟩, ⟨267, true, (71983/500000)⟩, ⟨236, true, (114/625)⟩, ⟨569, true, (181881/1000000)⟩, ⟨249, true, (255713/500000)⟩, ⟨256, true, (150057/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨36, true, (79607/500000)⟩, ⟨369, true, (28817/200000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 24, 26, 29, 31, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [20, 41, 43, 5, 71, 18, 70], ⟨37, true, (160357/1000000)⟩⟩, ⟨.polynomial 0, [39, 69, 9], ⟨156, false, (109633/250000)⟩⟩, ⟨.polynomial 28, [70, 68, 16], ⟨59, true, (367881/1000000)⟩⟩, ⟨.polynomial 29, [3, 65, 59], ⟨234, true, (333189/1000000)⟩⟩, ⟨.polynomial 30, [17, 65, 56], ⟨123, true, (921/2500)⟩⟩, ⟨.polynomial 31, [18, 64, 24], ⟨239, true, (83897/200000)⟩⟩, ⟨.polynomial 33, [22, 65, 20], ⟨259, true, (212469/500000)⟩⟩, ⟨.polynomial 34, [68, 19, 9], ⟨127, true, (33823/100000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (33823/100000)⟩, ⟨259, true, (212469/500000)⟩, ⟨239, true, (83897/200000)⟩, ⟨123, true, (921/2500)⟩, ⟨234, true, (333189/1000000)⟩, ⟨59, true, (367881/1000000)⟩, ⟨156, false, (109633/250000)⟩, ⟨37, true, (160357/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [20, 67, 17], ⟨279, true, (370609/1000000)⟩⟩, ⟨.polynomial 36, [65, 60, 13], ⟨346, true, (14811/50000)⟩⟩, ⟨.polynomial 37, [63, 61, 15], ⟨356, true, (70223/200000)⟩⟩, ⟨.polynomial 38, [64, 60, 21], ⟨359, true, (36219/100000)⟩⟩, ⟨.polynomial 39, [16, 15, 53], ⟨468, true, (329239/1000000)⟩⟩, ⟨.polynomial 40, [18, 56, 54], ⟨568, true, (70223/200000)⟩⟩, ⟨.polynomial 48, [9, 69, 79, 71, 50], ⟨138, true, (1987/15625)⟩⟩, ⟨.polynomial 3, [69, 57, 67, 59, 13], ⟨139, true, (2641/20000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (2641/20000)⟩, ⟨138, true, (1987/15625)⟩, ⟨568, true, (70223/200000)⟩, ⟨468, true, (329239/1000000)⟩, ⟨359, true, (36219/100000)⟩, ⟨356, true, (70223/200000)⟩, ⟨346, true, (14811/50000)⟩, ⟨279, true, (370609/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [68, 13, 58, 87, 0, 84, 54], ⟨369, true, (72541/500000)⟩⟩, ⟨.polynomial 49, [58, 13, 67, 39, 23, 79, 48], ⟨367, true, (93179/1000000)⟩⟩, ⟨.polynomial 9, [76, 10, 66, 18, 72, 80, 45], ⟨257, true, (623/5000)⟩⟩, ⟨.polynomial 10, [90, 78, 8, 91, 87, 13, 47], ⟨36, true, (160593/1000000)⟩⟩, ⟨.polynomial 42, [77, 79, 72, 35, 10, 80, 53], ⟨146, true, (165713/1000000)⟩⟩, ⟨.polynomial 11, [75, 80, 73, 14, 10, 81, 54], ⟨156, true, (161267/1000000)⟩⟩, ⟨.polynomial 13, [85, 75, 14, 80, 84, 76, 57], ⟨147, true, (94323/500000)⟩⟩, ⟨.polynomial 15, [99, 75, 91, 18, 97, 77, 62], ⟨256, true, (7551/50000)⟩⟩]
def state21 : List Endpoint := [⟨256, true, (7551/50000)⟩, ⟨147, true, (94323/500000)⟩, ⟨156, true, (161267/1000000)⟩, ⟨146, true, (165713/1000000)⟩, ⟨36, true, (160593/1000000)⟩, ⟨257, true, (623/5000)⟩, ⟨367, true, (93179/1000000)⟩, ⟨369, true, (72541/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [46, 8, 83, 81, 39, 76, 58], ⟨469, true, (192639/1000000)⟩⟩, ⟨.polynomial 43, [21, 66, 47, 75, 38, 28, 32], ⟨278, true, (27091/250000)⟩⟩, ⟨.polynomial 44, [94, 34, 4], ⟨15, true, (15309/40000)⟩⟩, ⟨.polynomial 22, [27, 8, 80], ⟨235, true, (364789/1000000)⟩⟩, ⟨.polynomial 24, [50, 87, 3], ⟨249, true, (256067/500000)⟩⟩, ⟨.polynomial 25, [5, 88, 43], ⟨259, true, (425901/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨13, true, (15309/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 84, 42, 30, 98, 15, 75], ⟨179, true, (51489/500000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (51489/500000)⟩, ⟨13, true, (15309/40000)⟩, ⟨259, true, (425901/1000000)⟩, ⟨249, true, (256067/500000)⟩, ⟨235, true, (364789/1000000)⟩, ⟨15, true, (15309/40000)⟩, ⟨278, true, (27091/250000)⟩, ⟨469, true, (192639/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [71, 84, 40, 12, 29, 20, 76], ⟨569, true, (2877/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 11, 41, 101, 111, 5, 28], ⟨236, true, (184707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [71, 1, 100, 102, 35, 15, 25], ⟨267, true, (72667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 91, 97, 35, 111, 106, 104], ⟨57, true, (6999/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 92, 98, 36, 6, 24, 81], ⟨579, true, (177841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 89, 98, 3, 28, 86, 5], ⟨679, true, (13491/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 21, 97, 4, 113, 7, 105], ⟨16, true, (128783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [72, 22, 98, 5, 75, 65], ⟨346, false, (692223/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, false, (692223/1000000)⟩, ⟨16, true, (128783/1000000)⟩, ⟨679, true, (13491/100000)⟩, ⟨579, true, (177841/1000000)⟩, ⟨57, true, (6999/31250)⟩, ⟨267, true, (72667/500000)⟩, ⟨236, true, (184707/1000000)⟩, ⟨569, true, (2877/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨346, false, (692223/1000000)⟩, ⟨16, true, (128783/1000000)⟩, ⟨679, true, (13491/100000)⟩, ⟨579, true, (177841/1000000)⟩, ⟨57, true, (6999/31250)⟩, ⟨267, true, (72667/500000)⟩, ⟨236, true, (184707/1000000)⟩, ⟨569, true, (2877/15625)⟩, ⟨249, true, (256067/500000)⟩, ⟨278, true, (27091/250000)⟩, ⟨469, true, (192639/1000000)⟩, ⟨256, true, (7551/50000)⟩, ⟨147, true, (94323/500000)⟩, ⟨156, true, (161267/1000000)⟩, ⟨146, true, (165713/1000000)⟩, ⟨36, true, (160593/1000000)⟩, ⟨367, true, (93179/1000000)⟩, ⟨369, true, (72541/500000)⟩, ⟨138, true, (1987/15625)⟩, ⟨568, true, (70223/200000)⟩, ⟨468, true, (329239/1000000)⟩, ⟨234, true, (333189/1000000)⟩, ⟨478, true, (126019/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 36, 43, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 14, 64, 26, 68, 58, 18], ⟨368, true, (101829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [36, 23, 10, 66, 12, 28, 20], ⟨567, true, (165611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [36, 12, 64, 28, 37, 30], ⟨468, false, (614769/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [36, 16, 67, 14, 68, 54, 15], ⟨467, true, (1381/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [29, 2, 20, 60, 62, 54, 24], ⟨478, true, (7893/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [34, 8, 58, 61, 60, 18, 51], ⟨167, true, (101431/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [3, 51, 1, 2, 86, 83, 82], ⟨27, true, (105203/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 52, 2, 3, 28, 13, 75], ⟨237, true, (148173/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (148173/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨167, true, (101431/1000000)⟩, ⟨478, true, (7893/62500)⟩, ⟨467, true, (1381/12500)⟩, ⟨468, false, (614769/1000000)⟩, ⟨567, true, (165611/1000000)⟩, ⟨368, true, (101829/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 53, 55, 6, 82, 23, 81], ⟨37, true, (160541/1000000)⟩⟩, ⟨.polynomial 0, [51, 80, 10], ⟨156, false, (438207/1000000)⟩⟩, ⟨.polynomial 28, [81, 79, 17], ⟨59, true, (23133/62500)⟩⟩, ⟨.polynomial 29, [3, 76, 70], ⟨234, true, (334173/1000000)⟩⟩, ⟨.polynomial 30, [18, 76, 67], ⟨123, true, (370707/1000000)⟩⟩, ⟨.polynomial 31, [19, 75, 30], ⟨239, true, (422789/1000000)⟩⟩, ⟨.polynomial 33, [25, 76, 21], ⟨259, true, (107037/250000)⟩⟩, ⟨.polynomial 34, [79, 20, 9], ⟨127, true, (67953/200000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (67953/200000)⟩, ⟨259, true, (107037/250000)⟩, ⟨239, true, (422789/1000000)⟩, ⟨123, true, (370707/1000000)⟩, ⟨234, true, (334173/1000000)⟩, ⟨59, true, (23133/62500)⟩, ⟨156, false, (438207/1000000)⟩, ⟨37, true, (160541/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [21, 78, 18], ⟨279, true, (93311/250000)⟩⟩, ⟨.polynomial 36, [76, 33, 13], ⟨346, true, (296659/1000000)⟩⟩, ⟨.polynomial 37, [74, 34, 16], ⟨356, true, (35179/100000)⟩⟩, ⟨.polynomial 38, [75, 72, 22], ⟨359, true, (363841/1000000)⟩⟩, ⟨.polynomial 39, [16, 15, 65], ⟨468, true, (41221/125000)⟩⟩, ⟨.polynomial 40, [19, 68, 66], ⟨568, true, (351611/1000000)⟩⟩, ⟨.polynomial 48, [9, 80, 90, 82, 62], ⟨138, true, (127493/1000000)⟩⟩, ⟨.polynomial 3, [80, 69, 78, 71, 13], ⟨139, true, (33037/250000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (33037/250000)⟩, ⟨138, true, (127493/1000000)⟩, ⟨568, true, (351611/1000000)⟩, ⟨468, true, (41221/125000)⟩, ⟨359, true, (363841/1000000)⟩, ⟨356, true, (35179/100000)⟩, ⟨346, true, (296659/1000000)⟩, ⟨279, true, (93311/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [79, 13, 70, 98, 0, 95, 66], ⟨369, true, (145413/1000000)⟩⟩, ⟨.polynomial 49, [70, 13, 79, 51, 24, 90, 60], ⟨367, true, (93353/1000000)⟩⟩, ⟨.polynomial 9, [87, 10, 78, 18, 83, 91, 57], ⟨257, true, (24991/200000)⟩⟩, ⟨.polynomial 10, [101, 89, 8, 102, 98, 13, 59], ⟨36, true, (32217/200000)⟩⟩, ⟨.polynomial 42, [88, 90, 83, 36, 10, 91, 65], ⟨146, true, (82927/500000)⟩⟩, ⟨.polynomial 11, [86, 91, 84, 14, 10, 92, 66], ⟨156, true, (161747/1000000)⟩⟩, ⟨.polynomial 13, [96, 86, 14, 91, 95, 87, 69], ⟨147, true, (94449/500000)⟩⟩, ⟨.polynomial 15, [110, 86, 102, 18, 108, 88, 74], ⟨256, true, (30269/200000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (30269/200000)⟩, ⟨147, true, (94449/500000)⟩, ⟨156, true, (161747/1000000)⟩, ⟨146, true, (82927/500000)⟩, ⟨36, true, (32217/200000)⟩, ⟨257, true, (24991/200000)⟩, ⟨367, true, (93353/1000000)⟩, ⟨369, true, (145413/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [58, 8, 94, 92, 40, 87, 70], ⟨469, true, (192773/1000000)⟩⟩, ⟨.polynomial 43, [21, 78, 59, 87, 39, 28, 33], ⟨278, true, (109023/1000000)⟩⟩, ⟨.polynomial 44, [105, 35, 4], ⟨15, true, (38353/100000)⟩⟩, ⟨.polynomial 22, [27, 8, 91], ⟨235, true, (22883/62500)⟩⟩, ⟨.polynomial 24, [62, 98, 3], ⟨249, true, (128067/250000)⟩⟩, ⟨.polynomial 25, [5, 99, 44], ⟨259, true, (428473/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨13, true, (38353/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 95, 43, 30, 109, 15, 87], ⟨179, true, (103003/1000000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (103003/1000000)⟩, ⟨13, true, (38353/100000)⟩, ⟨259, true, (428473/1000000)⟩, ⟨249, true, (128067/250000)⟩, ⟨235, true, (22883/62500)⟩, ⟨15, true, (38353/100000)⟩, ⟨278, true, (109023/1000000)⟩, ⟨469, true, (192773/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨179, true, (103003/1000000)⟩, ⟨13, true, (38353/100000)⟩, ⟨259, true, (428473/1000000)⟩, ⟨249, true, (128067/250000)⟩, ⟨235, true, (22883/62500)⟩, ⟨278, true, (109023/1000000)⟩, ⟨469, true, (192773/1000000)⟩, ⟨256, true, (30269/200000)⟩, ⟨147, true, (94449/500000)⟩, ⟨156, true, (161747/1000000)⟩, ⟨146, true, (82927/500000)⟩, ⟨36, true, (32217/200000)⟩, ⟨257, true, (24991/200000)⟩, ⟨367, true, (93353/1000000)⟩, ⟨369, true, (145413/1000000)⟩, ⟨138, true, (127493/1000000)⟩, ⟨568, true, (351611/1000000)⟩, ⟨468, true, (41221/125000)⟩, ⟨359, true, (363841/1000000)⟩, ⟨279, true, (93311/250000)⟩, ⟨123, true, (370707/1000000)⟩, ⟨234, true, (334173/1000000)⟩, ⟨59, true, (23133/62500)⟩, ⟨237, true, (148173/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨478, true, (7893/62500)⟩, ⟨16, true, (128783/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 27, 28, 29, 32, 33, 35, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 121] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [47, 59, 26, 11, 22, 18, 52], ⟨569, true, (184899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 10, 27, 76, 84, 5, 21], ⟨236, true, (185427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [47, 1, 75, 77, 26, 14, 21], ⟨267, true, (36439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [47, 66, 72, 26, 85, 81, 79], ⟨57, true, (223969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [48, 67, 73, 27, 6, 22, 57], ⟨579, true, (44609/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 64, 73, 3, 24, 62, 5], ⟨679, true, (135299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 20, 72, 4, 87, 7, 80], ⟨16, true, (64441/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [48, 21, 73, 5, 51, 41], ⟨346, false, (13843/20000)⟩⟩]
def state29 : List Endpoint := [⟨346, false, (13843/20000)⟩, ⟨16, true, (64441/500000)⟩, ⟨679, true, (135299/1000000)⟩, ⟨579, true, (44609/250000)⟩, ⟨57, true, (223969/1000000)⟩, ⟨267, true, (36439/250000)⟩, ⟨236, true, (185427/1000000)⟩, ⟨569, true, (184899/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 18, 76, 38, 80, 70, 23], ⟨368, true, (101913/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [48, 34, 14, 78, 16, 40, 25], ⟨567, true, (165751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [48, 16, 76, 40, 49, 42], ⟨468, false, (614763/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [48, 20, 79, 18, 80, 66, 19], ⟨467, true, (27641/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [41, 2, 25, 72, 74, 66, 29], ⟨478, true, (126363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [46, 8, 70, 73, 72, 22, 63], ⟨167, true, (10149/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 63, 1, 2, 35, 12, 86], ⟨237, true, (74241/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 64, 66, 5, 93, 26, 92], ⟨37, true, (160607/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (160607/1000000)⟩, ⟨237, true, (74241/500000)⟩, ⟨167, true, (10149/100000)⟩, ⟨478, true, (126363/1000000)⟩, ⟨467, true, (27641/250000)⟩, ⟨468, false, (614763/1000000)⟩, ⟨567, true, (165751/1000000)⟩, ⟨368, true, (101913/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 0, [62, 91, 9], ⟨156, false, (109527/250000)⟩⟩, ⟨.polynomial 28, [92, 90, 16], ⟨59, true, (370899/1000000)⟩⟩, ⟨.polynomial 29, [3, 87, 81], ⟨234, true, (167241/500000)⟩⟩, ⟨.polynomial 30, [17, 87, 78], ⟨123, true, (371427/1000000)⟩⟩, ⟨.polynomial 31, [18, 86, 34], ⟨239, true, (2649/6250)⟩⟩, ⟨.polynomial 33, [28, 87, 20], ⟨259, true, (107311/250000)⟩⟩, ⟨.polynomial 34, [90, 19, 8], ⟨127, true, (170123/500000)⟩⟩, ⟨.polynomial 35, [20, 89, 17], ⟨279, true, (74811/200000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (74811/200000)⟩, ⟨127, true, (170123/500000)⟩, ⟨259, true, (107311/250000)⟩, ⟨239, true, (2649/6250)⟩, ⟨123, true, (371427/1000000)⟩, ⟨234, true, (167241/500000)⟩, ⟨59, true, (370899/1000000)⟩, ⟨156, false, (109527/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [87, 37, 12], ⟨346, true, (296917/1000000)⟩⟩, ⟨.polynomial 37, [85, 38, 15], ⟨356, true, (44013/125000)⟩⟩, ⟨.polynomial 38, [86, 83, 21], ⟨359, true, (91109/250000)⟩⟩, ⟨.polynomial 39, [15, 14, 76], ⟨468, true, (329927/1000000)⟩⟩, ⟨.polynomial 40, [18, 79, 77], ⟨568, true, (351751/1000000)⟩⟩, ⟨.polynomial 48, [9, 91, 101, 93, 73], ⟨138, true, (25519/200000)⟩⟩, ⟨.polynomial 3, [91, 80, 89, 82, 13], ⟨139, true, (66089/500000)⟩⟩, ⟨.polynomial 6, [90, 13, 81, 109, 0, 106, 77], ⟨369, true, (5821/40000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (5821/40000)⟩, ⟨139, true, (66089/500000)⟩, ⟨138, true, (25519/200000)⟩, ⟨568, true, (351751/1000000)⟩, ⟨468, true, (329927/1000000)⟩, ⟨359, true, (91109/250000)⟩, ⟨356, true, (44013/125000)⟩, ⟨346, true, (296917/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨369, true, (5821/40000)⟩, ⟨139, true, (66089/500000)⟩, ⟨138, true, (25519/200000)⟩, ⟨568, true, (351751/1000000)⟩, ⟨468, true, (329927/1000000)⟩, ⟨359, true, (91109/250000)⟩, ⟨356, true, (44013/125000)⟩, ⟨346, true, (296917/1000000)⟩, ⟨279, true, (74811/200000)⟩, ⟨127, true, (170123/500000)⟩, ⟨259, true, (107311/250000)⟩, ⟨239, true, (2649/6250)⟩, ⟨123, true, (371427/1000000)⟩, ⟨234, true, (167241/500000)⟩, ⟨59, true, (370899/1000000)⟩, ⟨37, true, (160607/1000000)⟩, ⟨237, true, (74241/500000)⟩, ⟨478, true, (126363/1000000)⟩, ⟨368, true, (101913/1000000)⟩, ⟨346, false, (13843/20000)⟩, ⟨16, true, (64441/500000)⟩, ⟨57, true, (223969/1000000)⟩, ⟨236, true, (185427/1000000)⟩, ⟨569, true, (184899/1000000)⟩, ⟨249, true, (128067/250000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 23, 24, 25, 28, 30, 31, 35, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [48, 13, 57, 29, 18, 68, 38], ⟨367, true, (2919/31250)⟩⟩, ⟨.polynomial 9, [65, 10, 56, 17, 61, 69, 35], ⟨257, true, (62533/500000)⟩⟩, ⟨.polynomial 10, [78, 67, 8, 79, 76, 13, 37], ⟨36, true, (161253/1000000)⟩⟩, ⟨.polynomial 42, [66, 68, 61, 27, 10, 69, 43], ⟨146, true, (165903/1000000)⟩⟩, ⟨.polynomial 11, [64, 69, 62, 14, 10, 70, 44], ⟨156, true, (161921/1000000)⟩⟩, ⟨.polynomial 13, [74, 64, 14, 69, 73, 65, 47], ⟨147, true, (188977/1000000)⟩⟩, ⟨.polynomial 15, [86, 64, 80, 18, 84, 66, 52], ⟨256, true, (75723/500000)⟩⟩, ⟨.polynomial 16, [36, 8, 72, 70, 31, 65, 48], ⟨469, true, (96401/500000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (96401/500000)⟩, ⟨256, true, (75723/500000)⟩, ⟨147, true, (188977/1000000)⟩, ⟨156, true, (161921/1000000)⟩, ⟨146, true, (165903/1000000)⟩, ⟨36, true, (161253/1000000)⟩, ⟨257, true, (62533/500000)⟩, ⟨367, true, (2919/31250)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [21, 56, 37, 65, 30, 25, 27], ⟨278, true, (109227/1000000)⟩⟩, ⟨.polynomial 44, [83, 29, 4], ⟨15, true, (383803/1000000)⟩⟩, ⟨.polynomial 22, [26, 8, 69], ⟨235, true, (91637/250000)⟩⟩, ⟨.polynomial 24, [40, 76, 3], ⟨249, true, (512297/1000000)⟩⟩, ⟨.polynomial 25, [5, 77, 35], ⟨259, true, (85869/200000)⟩⟩, ⟨.polynomial 47, [3], ⟨13, true, (383803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 73, 35, 29, 87, 15, 65], ⟨179, true, (103011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 73, 35, 12, 29, 20, 66], ⟨569, true, (46291/250000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (46291/250000)⟩, ⟨179, true, (103011/1000000)⟩, ⟨13, true, (383803/1000000)⟩, ⟨259, true, (85869/200000)⟩, ⟨249, true, (512297/1000000)⟩, ⟨235, true, (91637/250000)⟩, ⟨15, true, (383803/1000000)⟩, ⟨278, true, (109227/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 11, 36, 90, 97, 5, 28], ⟨236, true, (185651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [61, 1, 89, 91, 42, 15, 25], ⟨267, true, (72943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [61, 80, 86, 34, 5, 23, 70], ⟨579, true, (178643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 77, 86, 2, 27, 75, 4], ⟨679, true, (135419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 20, 85, 3, 99, 6, 93], ⟨16, true, (32229/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [61, 21, 86, 4, 64, 54], ⟨346, false, (5537/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 18, 89, 51, 93, 83, 24], ⟨368, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [61, 40, 14, 91, 16, 53, 26], ⟨567, true, (165793/1000000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (165793/1000000)⟩, ⟨368, true, (101939/1000000)⟩, ⟨346, false, (5537/8000)⟩, ⟨16, true, (32229/250000)⟩, ⟨679, true, (135419/1000000)⟩, ⟨579, true, (178643/1000000)⟩, ⟨267, true, (72943/500000)⟩, ⟨236, true, (185651/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [61, 16, 89, 53, 62, 55], ⟨468, false, (307381/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [61, 20, 92, 18, 93, 79, 19], ⟨467, true, (11059/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [54, 2, 25, 85, 87, 79, 30], ⟨478, true, (25277/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [59, 8, 83, 86, 85, 22, 76], ⟨167, true, (12689/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 76, 1, 2, 41, 11, 99], ⟨237, true, (74289/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 77, 79, 5, 105, 26, 104], ⟨37, true, (16063/100000)⟩⟩, ⟨.polynomial 0, [75, 104, 9], ⟨156, false, (219037/500000)⟩⟩, ⟨.polynomial 28, [105, 103, 15], ⟨59, true, (92791/250000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (92791/250000)⟩, ⟨156, false, (219037/500000)⟩, ⟨37, true, (16063/100000)⟩, ⟨237, true, (74289/500000)⟩, ⟨167, true, (12689/125000)⟩, ⟨478, true, (25277/200000)⟩, ⟨467, true, (11059/100000)⟩, ⟨468, false, (307381/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨59, true, (92791/250000)⟩, ⟨156, false, (219037/500000)⟩, ⟨37, true, (16063/100000)⟩, ⟨237, true, (74289/500000)⟩, ⟨167, true, (12689/125000)⟩, ⟨478, true, (25277/200000)⟩, ⟨467, true, (11059/100000)⟩, ⟨567, true, (165793/1000000)⟩, ⟨368, true, (101939/1000000)⟩, ⟨346, false, (5537/8000)⟩, ⟨16, true, (32229/250000)⟩, ⟨679, true, (135419/1000000)⟩, ⟨579, true, (178643/1000000)⟩, ⟨267, true, (72943/500000)⟩, ⟨236, true, (185651/1000000)⟩, ⟨569, true, (46291/250000)⟩, ⟨249, true, (512297/1000000)⟩, ⟨256, true, (75723/500000)⟩, ⟨367, true, (2919/31250)⟩, ⟨369, true, (5821/40000)⟩, ⟨57, true, (223969/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 25, 31, 32, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [3, 64, 58], ⟨234, true, (167289/500000)⟩⟩, ⟨.polynomial 30, [15, 64, 55], ⟨123, true, (371651/1000000)⟩⟩, ⟨.polynomial 31, [16, 63, 21], ⟨239, true, (26511/62500)⟩⟩, ⟨.polynomial 33, [20, 64, 18], ⟨259, true, (42961/100000)⟩⟩, ⟨.polynomial 34, [67, 17, 8], ⟨127, true, (170199/500000)⟩⟩, ⟨.polynomial 35, [18, 66, 16], ⟨279, true, (74861/200000)⟩⟩, ⟨.polynomial 36, [64, 24, 12], ⟨346, true, (148499/500000)⟩⟩, ⟨.polynomial 37, [62, 25, 14], ⟨356, true, (352201/1000000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (352201/1000000)⟩, ⟨346, true, (148499/500000)⟩, ⟨279, true, (74861/200000)⟩, ⟨127, true, (170199/500000)⟩, ⟨259, true, (42961/100000)⟩, ⟨239, true, (26511/62500)⟩, ⟨123, true, (371651/1000000)⟩, ⟨234, true, (167289/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [63, 60, 20], ⟨359, true, (364643/1000000)⟩⟩, ⟨.polynomial 39, [15, 14, 53], ⟨468, true, (13199/40000)⟩⟩, ⟨.polynomial 40, [17, 56, 54], ⟨568, true, (351793/1000000)⟩⟩, ⟨.polynomial 48, [9, 68, 78, 70, 50], ⟨138, true, (63813/500000)⟩⟩, ⟨.polynomial 3, [68, 57, 66, 59, 13], ⟨139, true, (33047/250000)⟩⟩, ⟨.polynomial 6, [67, 13, 58, 85, 0, 83, 54], ⟨369, true, (36391/250000)⟩⟩, ⟨.polynomial 49, [58, 13, 67, 39, 22, 78, 48], ⟨367, true, (3737/40000)⟩⟩, ⟨.polynomial 9, [75, 10, 66, 18, 71, 79, 45], ⟨257, true, (125101/1000000)⟩⟩]
def state38 : List Endpoint := [⟨257, true, (125101/1000000)⟩, ⟨367, true, (3737/40000)⟩, ⟨369, true, (36391/250000)⟩, ⟨139, true, (33047/250000)⟩, ⟨138, true, (63813/500000)⟩, ⟨568, true, (351793/1000000)⟩, ⟨468, true, (13199/40000)⟩, ⟨359, true, (364643/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 10, [88, 77, 8, 89, 86, 13, 47], ⟨36, true, (161307/1000000)⟩⟩, ⟨.polynomial 42, [76, 78, 71, 33, 10, 79, 53], ⟨146, true, (41479/250000)⟩⟩, ⟨.polynomial 11, [74, 79, 72, 14, 10, 80, 54], ⟨156, true, (80989/500000)⟩⟩, ⟨.polynomial 13, [84, 74, 14, 79, 83, 75, 57], ⟨147, true, (94501/500000)⟩⟩, ⟨.polynomial 15, [96, 74, 90, 18, 94, 76, 62], ⟨256, true, (75739/500000)⟩⟩, ⟨.polynomial 16, [46, 8, 82, 80, 37, 75, 58], ⟨469, true, (192809/1000000)⟩⟩, ⟨.polynomial 43, [21, 66, 47, 75, 36, 27, 31], ⟨278, true, (109291/1000000)⟩⟩, ⟨.polynomial 44, [93, 33, 4], ⟨15, true, (191947/500000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (191947/500000)⟩, ⟨278, true, (109291/1000000)⟩, ⟨469, true, (192809/1000000)⟩, ⟨256, true, (75739/500000)⟩, ⟨147, true, (94501/500000)⟩, ⟨156, true, (80989/500000)⟩, ⟨146, true, (41479/250000)⟩, ⟨36, true, (161307/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [27, 8, 79], ⟨235, true, (366679/1000000)⟩⟩, ⟨.polynomial 24, [50, 86, 3], ⟨249, true, (32019/62500)⟩⟩, ⟨.polynomial 25, [5, 87, 41], ⟨259, true, (214821/500000)⟩⟩, ⟨.polynomial 47, [3], ⟨13, true, (191947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 83, 48, 30, 97, 15, 75], ⟨179, true, (103013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [71, 83, 39, 12, 29, 20, 76], ⟨569, true, (23157/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 11, 40, 100, 107, 5, 28], ⟨236, true, (92861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [71, 1, 99, 101, 52, 15, 25], ⟨267, true, (72963/500000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (72963/500000)⟩, ⟨236, true, (92861/500000)⟩, ⟨569, true, (23157/125000)⟩, ⟨179, true, (103013/1000000)⟩, ⟨13, true, (191947/500000)⟩, ⟨259, true, (214821/500000)⟩, ⟨249, true, (32019/62500)⟩, ⟨235, true, (366679/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [71, 90, 96, 35, 5, 23, 80], ⟨579, true, (89357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 87, 96, 2, 27, 85, 4], ⟨679, true, (4233/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 20, 95, 3, 109, 6, 103], ⟨16, true, (128927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [71, 21, 96, 4, 74, 64], ⟨346, false, (173029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 18, 99, 61, 103, 93, 24], ⟨368, true, (101947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [71, 42, 14, 101, 16, 63, 26], ⟨567, true, (82903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [71, 16, 99, 63, 72, 65], ⟨468, false, (614761/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [71, 20, 102, 18, 103, 89, 19], ⟨467, true, (55299/500000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (55299/500000)⟩, ⟨468, false, (614761/1000000)⟩, ⟨567, true, (82903/500000)⟩, ⟨368, true, (101947/1000000)⟩, ⟨346, false, (173029/250000)⟩, ⟨16, true, (128927/1000000)⟩, ⟨679, true, (4233/31250)⟩, ⟨579, true, (89357/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨467, true, (55299/500000)⟩, ⟨468, false, (614761/1000000)⟩, ⟨567, true, (82903/500000)⟩, ⟨368, true, (101947/1000000)⟩, ⟨346, false, (173029/250000)⟩, ⟨16, true, (128927/1000000)⟩, ⟨679, true, (4233/31250)⟩, ⟨579, true, (89357/500000)⟩, ⟨267, true, (72963/500000)⟩, ⟨236, true, (92861/500000)⟩, ⟨569, true, (23157/125000)⟩, ⟨249, true, (32019/62500)⟩, ⟨256, true, (75739/500000)⟩, ⟨156, true, (80989/500000)⟩, ⟨36, true, (161307/1000000)⟩, ⟨367, true, (3737/40000)⟩, ⟨369, true, (36391/250000)⟩, ⟨468, true, (13199/40000)⟩, ⟨234, true, (167289/500000)⟩, ⟨57, true, (223969/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨568, false, (694333/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 19, 21, 23, 25, 26, 30, 39, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [23, 2, 15, 52, 54, 46, 17], ⟨478, true, (15799/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [27, 8, 50, 53, 52, 14, 43], ⟨167, true, (101519/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 43, 1, 2, 20, 11, 66], ⟨237, true, (2322/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [25, 44, 46, 5, 72, 17, 71], ⟨37, true, (160637/1000000)⟩⟩, ⟨.polynomial 0, [42, 71, 9], ⟨156, false, (438063/1000000)⟩⟩, ⟨.polynomial 28, [72, 70, 15], ⟨59, true, (46407/125000)⟩⟩, ⟨.polynomial 29, [3, 67, 61], ⟨234, true, (20913/62500)⟩⟩, ⟨.polynomial 30, [16, 67, 58], ⟨123, true, (185861/500000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (185861/500000)⟩, ⟨234, true, (20913/62500)⟩, ⟨59, true, (46407/125000)⟩, ⟨156, false, (438063/1000000)⟩, ⟨37, true, (160637/1000000)⟩, ⟨237, true, (2322/15625)⟩, ⟨167, true, (101519/1000000)⟩, ⟨478, true, (15799/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [17, 66, 24], ⟨239, true, (212143/500000)⟩⟩, ⟨.polynomial 33, [21, 67, 19], ⟨259, true, (214867/500000)⟩⟩, ⟨.polynomial 34, [70, 18, 8], ⟨127, true, (68089/200000)⟩⟩, ⟨.polynomial 35, [19, 69, 17], ⟨279, true, (187191/500000)⟩⟩, ⟨.polynomial 36, [67, 27, 12], ⟨346, true, (297023/1000000)⟩⟩, ⟨.polynomial 37, [65, 28, 15], ⟨356, true, (352231/1000000)⟩⟩, ⟨.polynomial 38, [66, 63, 21], ⟨359, true, (182357/500000)⟩⟩, ⟨.polynomial 39, [15, 14, 56], ⟨468, true, (32999/100000)⟩⟩]
def state43 : List Endpoint := [⟨468, true, (32999/100000)⟩, ⟨359, true, (182357/500000)⟩, ⟨356, true, (352231/1000000)⟩, ⟨346, true, (297023/1000000)⟩, ⟨279, true, (187191/500000)⟩, ⟨127, true, (68089/200000)⟩, ⟨259, true, (214867/500000)⟩, ⟨239, true, (212143/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [18, 59, 57], ⟨568, true, (175903/500000)⟩⟩, ⟨.polynomial 48, [9, 71, 81, 73, 53], ⟨138, true, (31909/250000)⟩⟩, ⟨.polynomial 3, [71, 60, 69, 62, 13], ⟨139, true, (132191/1000000)⟩⟩, ⟨.polynomial 6, [70, 13, 61, 88, 0, 86, 57], ⟨369, true, (72789/500000)⟩⟩, ⟨.polynomial 49, [61, 13, 70, 44, 23, 81, 51], ⟨367, true, (93431/1000000)⟩⟩, ⟨.polynomial 9, [78, 10, 69, 18, 74, 82, 49], ⟨257, true, (15639/125000)⟩⟩, ⟨.polynomial 10, [91, 80, 8, 92, 89, 13, 51], ⟨36, true, (40331/250000)⟩⟩, ⟨.polynomial 42, [79, 81, 74, 34, 10, 82, 56], ⟨146, true, (1037/6250)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (1037/6250)⟩, ⟨36, true, (40331/250000)⟩, ⟨257, true, (15639/125000)⟩, ⟨367, true, (93431/1000000)⟩, ⟨369, true, (72789/500000)⟩, ⟨139, true, (132191/1000000)⟩, ⟨138, true, (31909/250000)⟩, ⟨568, true, (175903/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 11, [77, 82, 75, 14, 10, 83, 57], ⟨156, true, (161997/1000000)⟩⟩, ⟨.polynomial 13, [87, 77, 14, 82, 86, 78, 60], ⟨147, true, (189009/1000000)⟩⟩, ⟨.polynomial 15, [99, 77, 93, 18, 97, 79, 65], ⟨256, true, (2367/15625)⟩⟩, ⟨.polynomial 43, [20, 68, 51, 77, 36, 26, 31], ⟨278, true, (109311/1000000)⟩⟩, ⟨.polynomial 44, [95, 33, 3], ⟨15, true, (95981/250000)⟩⟩, ⟨.polynomial 22, [26, 7, 81], ⟨235, true, (1146/3125)⟩⟩, ⟨.polynomial 25, [3, 88, 40], ⟨259, true, (26859/62500)⟩⟩, ⟨.polynomial 47, [2], ⟨13, true, (95981/250000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (95981/250000)⟩, ⟨259, true, (26859/62500)⟩, ⟨235, true, (1146/3125)⟩, ⟨15, true, (95981/250000)⟩, ⟨278, true, (109311/1000000)⟩, ⟨256, true, (2367/15625)⟩, ⟨147, true, (189009/1000000)⟩, ⟨156, true, (161997/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 84, 51, 28, 98, 13, 76], ⟨179, true, (51507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [72, 84, 38, 10, 27, 18, 77], ⟨569, true, (185287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [72, 9, 39, 101, 108, 4, 26], ⟨236, true, (37149/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [72, 1, 100, 102, 55, 13, 23], ⟨267, true, (72969/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 91, 97, 33, 5, 21, 81], ⟨579, true, (89369/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 88, 97, 2, 25, 86, 4], ⟨679, true, (33867/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 18, 96, 3, 110, 6, 104], ⟨16, true, (128931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [72, 19, 97, 4, 75, 66], ⟨346, false, (692113/1000000)⟩⟩]
def state46 : List Endpoint := [⟨346, false, (692113/1000000)⟩, ⟨16, true, (128931/1000000)⟩, ⟨679, true, (33867/250000)⟩, ⟨579, true, (89369/500000)⟩, ⟨267, true, (72969/500000)⟩, ⟨236, true, (37149/200000)⟩, ⟨569, true, (185287/1000000)⟩, ⟨179, true, (51507/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨346, false, (692113/1000000)⟩, ⟨16, true, (128931/1000000)⟩, ⟨679, true, (33867/250000)⟩, ⟨579, true, (89369/500000)⟩, ⟨267, true, (72969/500000)⟩, ⟨236, true, (37149/200000)⟩, ⟨569, true, (185287/1000000)⟩, ⟨179, true, (51507/500000)⟩, ⟨278, true, (109311/1000000)⟩, ⟨256, true, (2367/15625)⟩, ⟨147, true, (189009/1000000)⟩, ⟨156, true, (161997/1000000)⟩, ⟨146, true, (1037/6250)⟩, ⟨367, true, (93431/1000000)⟩, ⟨369, true, (72789/500000)⟩, ⟨138, true, (31909/250000)⟩, ⟨568, true, (175903/500000)⟩, ⟨468, true, (32999/100000)⟩, ⟨234, true, (20913/62500)⟩, ⟨478, true, (15799/125000)⟩, ⟨468, false, (614761/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 33, 39, 41, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [32, 12, 58, 24, 62, 53, 15], ⟨368, true, (2039/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [32, 20, 9, 60, 10, 26, 17], ⟨567, true, (165809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [32, 13, 60, 11, 61, 48, 12], ⟨467, true, (553/5000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [26, 1, 16, 54, 56, 48, 20], ⟨478, true, (63197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [30, 7, 52, 55, 54, 15, 45], ⟨167, true, (101521/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [25, 45, 1, 2, 23, 10, 67], ⟨237, true, (74309/500000)⟩⟩, ⟨.polynomial 0, [44, 71, 7], ⟨156, false, (438059/1000000)⟩⟩, ⟨.polynomial 28, [72, 70, 13], ⟨59, true, (371287/1000000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (371287/1000000)⟩, ⟨156, false, (438059/1000000)⟩, ⟨237, true, (74309/500000)⟩, ⟨167, true, (101521/1000000)⟩, ⟨478, true, (63197/500000)⟩, ⟨467, true, (553/5000)⟩, ⟨567, true, (165809/1000000)⟩, ⟨368, true, (2039/20000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 29, [2, 67, 62], ⟨234, true, (167309/500000)⟩⟩, ⟨.polynomial 30, [14, 67, 59], ⟨123, true, (74349/200000)⟩⟩, ⟨.polynomial 31, [15, 66, 24], ⟨239, true, (424323/1000000)⟩⟩, ⟨.polynomial 33, [20, 67, 17], ⟨259, true, (17191/40000)⟩⟩, ⟨.polynomial 34, [70, 16, 7], ⟨127, true, (340459/1000000)⟩⟩, ⟨.polynomial 35, [17, 69, 15], ⟨279, true, (187203/500000)⟩⟩, ⟨.polynomial 37, [65, 27, 12], ⟨356, true, (4403/12500)⟩⟩, ⟨.polynomial 38, [66, 63, 18], ⟨359, true, (182369/500000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (182369/500000)⟩, ⟨356, true, (4403/12500)⟩, ⟨279, true, (187203/500000)⟩, ⟨127, true, (340459/1000000)⟩, ⟨259, true, (17191/40000)⟩, ⟨239, true, (424323/1000000)⟩, ⟨123, true, (74349/200000)⟩, ⟨234, true, (167309/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 39, [13, 12, 56], ⟨468, true, (164997/500000)⟩⟩, ⟨.polynomial 40, [15, 59, 57], ⟨568, true, (351809/1000000)⟩⟩, ⟨.polynomial 3, [70, 59, 68, 61, 11], ⟨139, true, (132193/1000000)⟩⟩, ⟨.polynomial 6, [69, 11, 60, 85, 0, 84, 57], ⟨369, true, (72791/500000)⟩⟩, ⟨.polynomial 50, [81, 21, 67, 88, 80, 85, 50], ⟨46, true, (20547/200000)⟩⟩, ⟨.polynomial 49, [61, 12, 70, 45, 20, 80, 52], ⟨367, true, (93433/1000000)⟩⟩, ⟨.polynomial 9, [77, 9, 69, 16, 74, 81, 50], ⟨257, true, (25023/200000)⟩⟩, ⟨.polynomial 10, [89, 79, 8, 90, 88, 12, 52], ⟨36, true, (16133/100000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (16133/100000)⟩, ⟨257, true, (25023/200000)⟩, ⟨367, true, (93433/1000000)⟩, ⟨46, true, (20547/200000)⟩, ⟨369, true, (72791/500000)⟩, ⟨139, true, (132193/1000000)⟩, ⟨568, true, (351809/1000000)⟩, ⟨468, true, (164997/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 11, [76, 80, 74, 12, 9, 81, 57], ⟨156, true, (162003/1000000)⟩⟩, ⟨.polynomial 13, [85, 76, 12, 80, 84, 77, 60], ⟨147, true, (47253/250000)⟩⟩, ⟨.polynomial 15, [96, 76, 91, 16, 94, 78, 65], ⟨256, true, (151491/1000000)⟩⟩, ⟨.polynomial 18, [93, 67, 92, 76, 3, 69, 50], ⟨78, true, (55237/500000)⟩⟩, ⟨.polynomial 43, [19, 68, 52, 77, 33, 24, 28], ⟨278, true, (54659/500000)⟩⟩, ⟨.polynomial 44, [94, 30, 4], ⟨15, true, (191967/500000)⟩⟩, ⟨.polynomial 22, [24, 7, 81], ⟨235, true, (366733/1000000)⟩⟩, ⟨.polynomial 25, [4, 87, 37], ⟨259, true, (214889/500000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (214889/500000)⟩, ⟨235, true, (366733/1000000)⟩, ⟨15, true, (191967/500000)⟩, ⟨278, true, (54659/500000)⟩, ⟨78, true, (55237/500000)⟩, ⟨256, true, (151491/1000000)⟩, ⟨147, true, (47253/250000)⟩, ⟨156, true, (162003/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨259, true, (214889/500000)⟩, ⟨235, true, (366733/1000000)⟩, ⟨15, true, (191967/500000)⟩, ⟨278, true, (54659/500000)⟩, ⟨78, true, (55237/500000)⟩, ⟨256, true, (151491/1000000)⟩, ⟨147, true, (47253/250000)⟩, ⟨156, true, (162003/1000000)⟩, ⟨36, true, (16133/100000)⟩, ⟨257, true, (25023/200000)⟩, ⟨367, true, (93433/1000000)⟩, ⟨46, true, (20547/200000)⟩, ⟨369, true, (72791/500000)⟩, ⟨139, true, (132193/1000000)⟩, ⟨568, true, (351809/1000000)⟩, ⟨468, true, (164997/500000)⟩, ⟨359, true, (182369/500000)⟩, ⟨279, true, (187203/500000)⟩, ⟨123, true, (74349/200000)⟩, ⟨234, true, (167309/500000)⟩, ⟨59, true, (371287/1000000)⟩, ⟨237, true, (74309/500000)⟩, ⟨478, true, (63197/500000)⟩, ⟨16, true, (128931/1000000)⟩, ⟨179, true, (51507/500000)⟩, ⟨468, false, (614761/1000000)⟩, ⟨27, true, (105203/1000000)⟩, ⟨47, true, (104123/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 23, 24, 26, 28, 33, 39, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [2], ⟨13, true, (191967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [42, 52, 24, 9, 21, 17, 45], ⟨569, true, (92649/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [42, 9, 25, 66, 71, 3, 20], ⟨236, true, (23219/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [42, 1, 65, 67, 29, 12, 20], ⟨267, true, (72971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [42, 59, 64, 25, 70, 12, 15], ⟨67, true, (5241/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [43, 60, 65, 26, 5, 21, 50], ⟨579, true, (89373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 57, 65, 3, 23, 55, 30], ⟨679, true, (135471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 19, 64, 4, 74, 6, 70], ⟨16, true, (32233/250000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (32233/250000)⟩, ⟨679, true, (135471/1000000)⟩, ⟨579, true, (89373/500000)⟩, ⟨67, true, (5241/50000)⟩, ⟨267, true, (72971/500000)⟩, ⟨236, true, (23219/125000)⟩, ⟨569, true, (92649/500000)⟩, ⟨13, true, (191967/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [44, 20, 65, 5, 46, 40], ⟨346, false, (43257/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [44, 31, 12, 69, 14, 39, 23], ⟨567, true, (165811/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [44, 17, 69, 15, 70, 57, 16], ⟨467, true, (110601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [39, 1, 21, 63, 65, 57, 26], ⟨478, true, (25279/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [43, 6, 61, 64, 63, 19, 55], ⟨167, true, (50761/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [38, 55, 1, 2, 32, 10, 74], ⟨237, true, (148621/1000000)⟩⟩, ⟨.polynomial 51, [41, 18, 2], ⟨48, true, (5328/15625)⟩⟩, ⟨.polynomial 28, [79, 77, 13], ⟨59, true, (185649/500000)⟩⟩]
def state52 : List Endpoint := [⟨59, true, (185649/500000)⟩, ⟨48, true, (5328/15625)⟩, ⟨237, true, (148621/1000000)⟩, ⟨167, true, (50761/500000)⟩, ⟨478, true, (25279/200000)⟩, ⟨467, true, (110601/1000000)⟩, ⟨567, true, (165811/1000000)⟩, ⟨346, false, (43257/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨59, true, (185649/500000)⟩, ⟨48, true, (5328/15625)⟩, ⟨237, true, (148621/1000000)⟩, ⟨167, true, (50761/500000)⟩, ⟨478, true, (25279/200000)⟩, ⟨467, true, (110601/1000000)⟩, ⟨567, true, (165811/1000000)⟩, ⟨346, false, (43257/62500)⟩, ⟨16, true, (32233/250000)⟩, ⟨679, true, (135471/1000000)⟩, ⟨67, true, (5241/50000)⟩, ⟨267, true, (72971/500000)⟩, ⟨236, true, (23219/125000)⟩, ⟨569, true, (92649/500000)⟩, ⟨78, true, (55237/500000)⟩, ⟨256, true, (151491/1000000)⟩, ⟨367, true, (93433/1000000)⟩, ⟨139, true, (132193/1000000)⟩, ⟨468, false, (614761/1000000)⟩, ⟨246, true, (45299/200000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 20, 21, 26, 29, 41, 45, 49, 52, 56, 57, 58, 59, 60, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [8, 10, 3], ⟨17, true, (167637/500000)⟩⟩, ⟨.polynomial 29, [3, 39, 34], ⟨234, true, (334621/1000000)⟩⟩, ⟨.polynomial 30, [14, 39, 31], ⟨123, true, (46469/125000)⟩⟩, ⟨.polynomial 33, [18, 38, 16], ⟨259, true, (429789/1000000)⟩⟩, ⟨.polynomial 34, [41, 15, 7], ⟨127, true, (21279/62500)⟩⟩, ⟨.polynomial 35, [16, 40, 14], ⟨279, true, (374413/1000000)⟩⟩, ⟨.polynomial 37, [36, 22, 12], ⟨356, true, (88061/250000)⟩⟩, ⟨.polynomial 39, [12, 11, 31], ⟨468, true, (82499/250000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (82499/250000)⟩, ⟨356, true, (88061/250000)⟩, ⟨279, true, (374413/1000000)⟩, ⟨127, true, (21279/62500)⟩, ⟨259, true, (429789/1000000)⟩, ⟨123, true, (46469/125000)⟩, ⟨234, true, (334621/1000000)⟩, ⟨17, true, (167637/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [37, 8, 33, 50, 25, 49, 30], ⟨369, true, (9099/62500)⟩⟩, ⟨.polynomial 9, [43, 4, 36, 11, 40, 47, 29], ⟨257, true, (125117/1000000)⟩⟩, ⟨.polynomial 11, [41, 45, 39, 6, 3, 46, 31], ⟨156, true, (32401/200000)⟩⟩, ⟨.polynomial 15, [56, 40, 52, 8, 54, 42, 34], ⟨256, true, (37873/250000)⟩⟩, ⟨.polynomial 43, [10, 36, 31, 40, 24, 16, 19], ⟨278, true, (2733/25000)⟩⟩, ⟨.polynomial 44, [54, 21, 2], ⟨15, true, (383937/1000000)⟩⟩, ⟨.polynomial 22, [16, 4, 44], ⟨235, true, (183369/500000)⟩⟩, ⟨.polynomial 23, [27, 50, 6], ⟨239, true, (26521/62500)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (26521/62500)⟩, ⟨235, true, (183369/500000)⟩, ⟨15, true, (383937/1000000)⟩, ⟨278, true, (2733/25000)⟩, ⟨256, true, (37873/250000)⟩, ⟨156, true, (32401/200000)⟩, ⟨257, true, (125117/1000000)⟩, ⟨369, true, (9099/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 46, [54, 3, 20], ⟨248, true, (65743/200000)⟩⟩, ⟨.polynomial 25, [5, 52, 30], ⟨259, true, (42979/100000)⟩⟩, ⟨.polynomial 47, [4], ⟨13, true, (383937/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [41, 8, 27, 60, 65, 4, 16], ⟨236, true, (37151/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 11, 55, 0, 64, 1, 60], ⟨16, true, (128933/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [39, 45, 25, 26, 19, 1, 60], ⟨237, true, (74311/500000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (74311/500000)⟩, ⟨16, true, (128933/1000000)⟩, ⟨236, true, (37151/200000)⟩, ⟨13, true, (383937/1000000)⟩, ⟨259, true, (42979/100000)⟩, ⟨248, true, (65743/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-383937/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-5328/15625),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-185649/500000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-26521/62500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-65743/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-42979/100000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-82499/250000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-128933/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-74311/500000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-25279/200000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-167637/500000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-55237/500000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-374413/1000000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor21 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (383937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((383937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (5328/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((5328/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (185649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((185649/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (26521/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((26521/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (65743/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((65743/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (42979/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((42979/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (82499/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((82499/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (128933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((128933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (74311/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((74311/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (25279/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((25279/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (167637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((167637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (55237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((55237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (374413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((374413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(391321/1000000)), ((328507/500000),(220/251)), ((33861/62500),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((524591/1000000),(156699/200000)), ((294981/1000000),(110777/200000)), ((101431/125000),1), ((31/251),(431013/1000000)), ((31/251),(365079/1000000)), ((206347/250000),1)]

def box0 : Box := [((31/251),(438457/1000000)), ((31/251),(452159/1000000)), ((547841/1000000),(220/251)), ((529671/1000000),(220/251)), ((110659/200000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(501461/1000000)), ((31/251),(452877/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(438457/1000000)⟩, ⟨1,11,false,(535503/1000000)⟩, ⟨2,4,true,(547123/1000000)⟩, ⟨2,12,false,(452877/1000000)⟩, ⟨3,1,false,(452159/1000000)⟩, ⟨3,2,true,(547841/1000000)⟩, ⟨4,11,false,(501461/1000000)⟩, ⟨5,4,true,(110659/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(438457/1000000)), ((31/251),(452159/1000000)), ((547841/1000000),(220/251)), ((529671/1000000),(220/251)), ((110659/200000),(220/251)), ((71339/125000),(220/251)), ((42807/250000),(208637/500000)), ((88279/250000),(299581/500000)), ((406833/1000000),(832143/1000000)), ((3084/15625),(161721/250000)), ((358829/500000),1), ((31/251),(499999/1000000)), ((31/251),(89341/200000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(89341/200000)⟩, ⟨6,10,true,(358829/500000)⟩, ⟨7,11,false,(499999/1000000)⟩, ⟨8,6,true,(42807/250000)⟩, ⟨9,5,true,(71339/125000)⟩, ⟨9,7,false,(299581/500000)⟩, ⟨10,9,true,(3084/15625)⟩, ⟨11,8,false,(832143/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(18499/50000)), ((31/251),(452159/1000000)), ((547841/1000000),(220/251)), ((529671/1000000),(220/251)), ((110659/200000),(220/251)), ((71339/125000),(220/251)), ((43301/200000),(23097/62500)), ((200419/500000),(299581/500000)), ((456809/1000000),(832143/1000000)), ((227199/1000000),(602533/1000000)), ((358829/500000),1), ((31/251),(499999/1000000)), ((31/251),(89341/200000)), ((732679/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(222629/500000)⟩, ⟨13,9,true,(227199/1000000)⟩, ⟨14,0,false,(18499/50000)⟩, ⟨14,6,false,(23097/62500)⟩, ⟨14,7,true,(200419/500000)⟩, ⟨15,8,true,(456809/1000000)⟩, ⟨15,9,false,(602533/1000000)⟩, ⟨16,6,true,(43301/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(18499/50000)), ((31/251),(452159/1000000)), ((297237/500000),(220/251)), ((529671/1000000),(220/251)), ((110659/200000),(220/251)), ((613047/1000000),(220/251)), ((43301/200000),(23097/62500)), ((200419/500000),(299581/500000)), ((248959/500000),(156699/200000)), ((227199/1000000),(602533/1000000)), ((90293/125000),1), ((31/251),(45531/100000)), ((31/251),(89341/200000)), ((193419/250000),1)]
def cutGroup3 : List Cut := [⟨17,8,false,(156699/200000)⟩, ⟨18,8,true,(248959/500000)⟩, ⟨19,2,true,(110659/200000)⟩, ⟨20,5,true,(613047/1000000)⟩, ⟨6,10,true,(90293/125000)⟩, ⟨21,13,true,(193419/250000)⟩, ⟨7,11,false,(45531/100000)⟩, ⟨9,2,true,(297237/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(266629/1000000)), ((31/251),(452159/1000000)), ((297237/500000),(220/251)), ((529671/1000000),(220/251)), ((328507/500000),(220/251)), ((673241/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((248959/500000),(156699/200000)), ((25533/100000),(602533/1000000)), ((90293/125000),1), ((31/251),(45531/100000)), ((31/251),(89341/200000)), ((193419/250000),1)]
def cutGroup4 : List Cut := [⟨9,5,true,(673241/1000000)⟩, ⟨9,7,false,(110777/200000)⟩, ⟨13,9,true,(233979/1000000)⟩, ⟨22,9,true,(25533/100000)⟩, ⟨14,0,false,(266629/1000000)⟩, ⟨14,4,true,(328507/500000)⟩, ⟨14,6,false,(12971/40000)⟩, ⟨14,7,true,(89223/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(266629/1000000)), ((31/251),(81419/200000)), ((328507/500000),(220/251)), ((33861/62500),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((248959/500000),(156699/200000)), ((25533/100000),(110777/200000)), ((101431/125000),1), ((31/251),(45531/100000)), ((31/251),(365079/1000000)), ((206347/250000),1)]
def cutGroup5 : List Cut := [⟨15,9,false,(110777/200000)⟩, ⟨16,1,false,(81419/200000)⟩, ⟨16,12,false,(365079/1000000)⟩, ⟨19,2,true,(328507/500000)⟩, ⟨6,10,true,(101431/125000)⟩, ⟨21,13,true,(206347/250000)⟩, ⟨7,3,true,(33861/62500)⟩, ⟨9,5,true,(733371/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨22,9,true,(294981/1000000)⟩, ⟨22,11,false,(431013/1000000)⟩, ⟨15,8,true,(524591/1000000)⟩, ⟨16,1,false,(391321/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-158498834667/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-130059633/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-37649761869/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-213168613071/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-9824418021571/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((20465039774697/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-58870175081/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2618345918079/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1654490895869/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-637413871553/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-258219489303/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-722340398611161/15750250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (8150874617/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (33131449/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (107113937649/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (1654490895869/10040000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (1611913149/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (23705926539/200000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (158498834667/1000000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (3124285144777/7843750000000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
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
    cap_seed hs (3,5,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((33131449/50200000))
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
    cap_seed hs (2,5,1) true (51444868701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51444868701/63001000000))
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
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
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
    cap_seed hs (0,3,4) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (107113937649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-107113937649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (1654490895869/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1654490895869/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (166640601927/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-166640601927/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (141925221/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-141925221/251000000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1611913149/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1611913149/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (131679170601/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-131679170601/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11556131299/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11556131299/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (23705926539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-23705926539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (158498834667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-158498834667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3124285144777/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3124285144777/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (6396757/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-6396757/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (689722441/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-689722441/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (1,[257, 34]), (-1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 60, 29], ⟨49, true, (350789/1000000)⟩⟩, ⟨.polynomial 1, [58, 50, 38], ⟨123, true, (304529/1000000)⟩⟩, ⟨.polynomial 2, [59, 48, 38], ⟨239, true, (304529/1000000)⟩⟩, ⟨.polynomial 3, [41, 37, 27], ⟨359, true, (293113/1000000)⟩⟩, ⟨.polynomial 4, [71, 66, 70, 68, 19], ⟨46, true, (24053/250000)⟩⟩, ⟨.polynomial 5, [3, 46, 60, 49, 17], ⟨138, true, (30647/250000)⟩⟩, ⟨.polynomial 6, [46, 29, 43, 32, 7], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 7, [61, 76, 39, 87, 58, 78, 28], ⟨257, true, (123349/1000000)⟩⟩]
def state0 : List Endpoint := [⟨257, true, (123349/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (30647/250000)⟩, ⟨46, true, (24053/250000)⟩, ⟨359, true, (293113/1000000)⟩, ⟨239, true, (304529/1000000)⟩, ⟨123, true, (304529/1000000)⟩, ⟨49, true, (350789/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 7, 31, 80, 1, 3, 25], ⟨369, true, (56939/500000)⟩⟩, ⟨.polynomial 9, [0, 87, 55, 80, 6, 73, 22], ⟨236, true, (168171/1000000)⟩⟩, ⟨.polynomial 10, [47, 73, 33, 81, 3, 74, 25], ⟨369, true, (155449/1000000)⟩⟩, ⟨.polynomial 11, [82, 62, 49, 90, 80, 65, 23], ⟨57, true, (80657/500000)⟩⟩, ⟨.polynomial 12, [50, 62, 46, 66, 8, 63, 24], ⟨579, true, (27851/200000)⟩⟩, ⟨.polynomial 13, [84, 59, 52, 86, 77, 10, 31], ⟨259, true, (36949/125000)⟩⟩, ⟨.polynomial 14, [58, 60, 51, 64, 57, 61, 23], ⟨146, true, (174199/1000000)⟩⟩, ⟨.polynomial 15, [94, 53, 66, 86, 90, 60, 26], ⟨47, true, (59017/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (59017/500000)⟩, ⟨146, true, (174199/1000000)⟩, ⟨259, true, (36949/125000)⟩, ⟨579, true, (27851/200000)⟩, ⟨57, true, (80657/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (168171/1000000)⟩, ⟨369, true, (56939/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 54, 64, 61, 67, 56, 27], ⟨147, true, (8329/40000)⟩⟩, ⟨.polynomial 17, [95, 54, 81, 15, 93, 57, 36], ⟨256, true, (8109/50000)⟩⟩, ⟨.polynomial 18, [70, 11, 64, 62, 68, 55, 28], ⟨469, true, (206247/1000000)⟩⟩, ⟨.polynomial 19, [1, 12, 65, 59, 5, 56, 29], ⟨569, true, (175309/1000000)⟩⟩, ⟨.polynomial 20, [91, 42, 84, 55, 90, 45, 24], ⟨78, true, (32609/250000)⟩⟩, ⟨.polynomial 21, [5, 0, 49], ⟨48, true, (34147/100000)⟩⟩, ⟨.polynomial 22, [86, 82, 2], ⟨59, true, (361309/1000000)⟩⟩, ⟨.polynomial 23, [79, 15, 61], ⟨235, true, (309349/1000000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (309349/1000000)⟩, ⟨59, true, (361309/1000000)⟩, ⟨48, true, (34147/100000)⟩, ⟨78, true, (32609/250000)⟩, ⟨569, true, (175309/1000000)⟩, ⟨469, true, (206247/1000000)⟩, ⟨256, true, (8109/50000)⟩, ⟨147, true, (8329/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [14, 70, 13], ⟨239, true, (20831/50000)⟩⟩, ⟨.polynomial 25, [7, 71, 5], ⟨259, true, (430489/1000000)⟩⟩, ⟨.polynomial 26, [64, 60, 13], ⟨359, true, (65051/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 65, 15, 96, 5, 68, 58], ⟨478, true, (119363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 66, 16, 97, 89, 21, 54], ⟨179, true, (13331/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 66, 91, 99, 96, 74, 62], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 67, 92, 100, 89, 64, 1], ⟨679, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [47, 3, 10, 15, 111, 89, 86], ⟨237, true, (125219/1000000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (125219/1000000)⟩, ⟨679, true, (122841/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨179, true, (13331/125000)⟩, ⟨478, true, (119363/1000000)⟩, ⟨359, true, (65051/200000)⟩, ⟨259, true, (430489/1000000)⟩, ⟨239, true, (20831/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨237, true, (125219/1000000)⟩, ⟨679, true, (122841/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨478, true, (119363/1000000)⟩, ⟨359, true, (65051/200000)⟩, ⟨259, true, (430489/1000000)⟩, ⟨239, true, (20831/50000)⟩, ⟨235, true, (309349/1000000)⟩, ⟨59, true, (361309/1000000)⟩, ⟨569, true, (175309/1000000)⟩, ⟨469, true, (206247/1000000)⟩, ⟨256, true, (8109/50000)⟩, ⟨147, true, (8329/40000)⟩, ⟨47, true, (59017/500000)⟩, ⟨146, true, (174199/1000000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨257, true, (123349/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (30647/250000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 21, 24, 25, 26, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 54, 55, 57, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 90, 92, 93, 94, 96, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [32, 39, 66, 67, 79, 61, 60], ⟨246, true, (122261/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [33, 40, 67, 68, 76, 17, 58], ⟨267, true, (7741/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [34, 41, 68, 69, 15, 44, 14], ⟨467, true, (115899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [33, 12, 67, 70, 83, 10, 9], ⟨236, true, (169087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [33, 55, 63, 4, 82, 76, 73], ⟨57, true, (257079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [34, 56, 64, 5, 16, 53, 7], ⟨567, true, (8303/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [35, 57, 65, 6, 11, 10, 46], ⟨579, true, (173283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [33, 22, 62, 3, 35, 28], ⟨356, false, (659989/1000000)⟩⟩]
def state4 : List Endpoint := [⟨356, false, (659989/1000000)⟩, ⟨579, true, (173283/1000000)⟩, ⟨567, true, (8303/50000)⟩, ⟨57, true, (257079/1000000)⟩, ⟨236, true, (169087/1000000)⟩, ⟨467, true, (115899/1000000)⟩, ⟨267, true, (7741/62500)⟩, ⟨246, true, (122261/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 22, 66, 7, 70, 58, 26], ⟨368, true, (50627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 19, 64, 8, 86, 77, 74], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [34, 20, 65, 9, 70, 66], ⟨126, true, (95803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [32, 4, 55, 58, 57, 50, 47], ⟨167, true, (12901/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [32, 47, 15, 9, 75, 8, 74], ⟨237, true, (68857/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [32, 48, 50, 7, 91, 89, 87], ⟨27, true, (108711/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [33, 49, 51, 8, 86, 85, 84], ⟨37, true, (11623/62500)⟩⟩, ⟨.polynomial 27, [86, 5, 61], ⟨13, true, (200653/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (200653/500000)⟩, ⟨37, true, (11623/62500)⟩, ⟨27, true, (108711/1000000)⟩, ⟨237, true, (68857/500000)⟩, ⟨167, true, (12901/125000)⟩, ⟨126, true, (95803/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨368, true, (50627/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [83, 6, 55], ⟨15, true, (200653/500000)⟩⟩, ⟨.polynomial 29, [4, 76, 68], ⟨234, true, (161857/500000)⟩⟩, ⟨.polynomial 1, [14, 7, 64], ⟨123, true, (35789/100000)⟩⟩, ⟨.polynomial 2, [15, 74, 34], ⟨239, true, (6524/15625)⟩⟩, ⟨.polynomial 30, [19, 75, 30], ⟨249, true, (543769/1000000)⟩⟩, ⟨.polynomial 31, [10, 19, 9], ⟨127, true, (322867/1000000)⟩⟩, ⟨.polynomial 32, [20, 77, 23], ⟨279, true, (339697/1000000)⟩⟩, ⟨.polynomial 3, [70, 67, 16], ⟨359, true, (359283/1000000)⟩⟩]
def state6 : List Endpoint := [⟨359, true, (359283/1000000)⟩, ⟨279, true, (339697/1000000)⟩, ⟨127, true, (322867/1000000)⟩, ⟨249, true, (543769/1000000)⟩, ⟨239, true, (6524/15625)⟩, ⟨123, true, (35789/100000)⟩, ⟨234, true, (161857/500000)⟩, ⟨15, true, (200653/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [21, 27, 59], ⟨468, true, (164131/500000)⟩⟩, ⟨.polynomial 34, [97, 15, 9, 92, 57], ⟨36, true, (37721/200000)⟩⟩, ⟨.polynomial 5, [7, 76, 88, 79, 55], ⟨138, true, (130107/1000000)⟩⟩, ⟨.polynomial 35, [95, 73, 17, 80, 60], ⟨146, true, (8971/50000)⟩⟩, ⟨.polynomial 36, [11, 74, 18, 77, 61], ⟨156, true, (37721/200000)⟩⟩, ⟨.polynomial 9, [44, 107, 84, 101, 9, 96, 59], ⟨236, true, (7841/40000)⟩⟩, ⟨.polynomial 37, [66, 108, 85, 13, 86, 97, 60], ⟨126, true, (96341/1000000)⟩⟩, ⟨.polynomial 10, [77, 39, 67, 103, 48, 98, 63], ⟨369, true, (167047/1000000)⟩⟩]
def state7 : List Endpoint := [⟨369, true, (167047/1000000)⟩, ⟨126, true, (96341/1000000)⟩, ⟨236, true, (7841/40000)⟩, ⟨156, true, (37721/200000)⟩, ⟨146, true, (8971/50000)⟩, ⟨138, true, (130107/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨468, true, (164131/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨369, true, (167047/1000000)⟩, ⟨126, true, (96341/1000000)⟩, ⟨236, true, (7841/40000)⟩, ⟨156, true, (37721/200000)⟩, ⟨146, true, (8971/50000)⟩, ⟨138, true, (130107/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨468, true, (164131/500000)⟩, ⟨359, true, (359283/1000000)⟩, ⟨279, true, (339697/1000000)⟩, ⟨127, true, (322867/1000000)⟩, ⟨249, true, (543769/1000000)⟩, ⟨123, true, (35789/100000)⟩, ⟨234, true, (161857/500000)⟩, ⟨13, true, (200653/500000)⟩, ⟨37, true, (11623/62500)⟩, ⟨27, true, (108711/1000000)⟩, ⟨237, true, (68857/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨368, true, (50627/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨567, true, (8303/50000)⟩, ⟨57, true, (257079/1000000)⟩, ⟨246, true, (122261/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨259, true, (430489/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 22, 23, 24, 26, 27, 31, 34, 37, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [42, 70, 51, 67, 19, 22, 38], ⟨367, true, (54639/500000)⟩⟩, ⟨.polynomial 39, [60, 11, 50, 18, 55, 63, 31], ⟨257, true, (33653/250000)⟩⟩, ⟨.polynomial 16, [65, 55, 12, 61, 64, 56, 37], ⟨147, true, (10771/50000)⟩⟩, ⟨.polynomial 17, [77, 55, 70, 15, 75, 57, 43], ⟨256, true, (169699/1000000)⟩⟩, ⟨.polynomial 40, [76, 30, 64, 18, 75, 56, 38], ⟨69, true, (94467/1000000)⟩⟩, ⟨.polynomial 18, [28, 31, 65, 63, 16, 57, 39], ⟨469, true, (218231/1000000)⟩⟩, ⟨.polynomial 19, [2, 32, 66, 60, 31, 58, 40], ⟨569, true, (98111/500000)⟩⟩, ⟨.polynomial 41, [13, 25, 59], ⟨13, true, (20713/50000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (20713/50000)⟩, ⟨569, true, (98111/500000)⟩, ⟨469, true, (218231/1000000)⟩, ⟨69, true, (94467/1000000)⟩, ⟨256, true, (169699/1000000)⟩, ⟨147, true, (10771/50000)⟩, ⟨257, true, (33653/250000)⟩, ⟨367, true, (54639/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [75, 26, 11], ⟨15, true, (20713/50000)⟩⟩, ⟨.polynomial 22, [76, 4, 2], ⟨59, true, (383689/1000000)⟩⟩, ⟨.polynomial 43, [12, 11, 62], ⟨123, true, (192683/500000)⟩⟩, ⟨.polynomial 24, [13, 71, 11], ⟨239, true, (57009/125000)⟩⟩, ⟨.polynomial 25, [8, 72, 5], ⟨259, true, (458921/1000000)⟩⟩, ⟨.polynomial 44, [66, 12, 34], ⟨356, true, (184169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 67, 36, 29, 80, 40, 59], ⟨179, true, (114751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [55, 67, 33, 21, 6, 69], ⟨156, true, (19043/100000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (19043/100000)⟩, ⟨179, true, (114751/1000000)⟩, ⟨356, true, (184169/500000)⟩, ⟨259, true, (458921/1000000)⟩, ⟨239, true, (57009/125000)⟩, ⟨123, true, (192683/500000)⟩, ⟨59, true, (383689/1000000)⟩, ⟨15, true, (20713/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [55, 0, 34, 83, 86, 8], ⟨36, true, (19043/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 1, 35, 84, 92, 81, 80], ⟨246, true, (122459/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [55, 11, 13, 85, 34, 16, 27], ⟨267, true, (72483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [55, 75, 81, 36, 93, 89, 87], ⟨57, true, (257257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [56, 76, 82, 37, 16, 6, 44], ⟨567, true, (21517/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [57, 77, 83, 38, 8, 29, 67], ⟨579, true, (45521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 74, 23, 24, 31, 72, 7], ⟨679, true, (67111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 23, 83, 25, 96, 15, 89], ⟨16, true, (66339/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (66339/500000)⟩, ⟨679, true, (67111/500000)⟩, ⟨579, true, (45521/250000)⟩, ⟨567, true, (21517/125000)⟩, ⟨57, true, (257257/1000000)⟩, ⟨267, true, (72483/500000)⟩, ⟨246, true, (122459/500000)⟩, ⟨36, true, (19043/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 28, 25, 6, 89, 79, 29], ⟨368, true, (12921/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [56, 9, 26, 21, 87, 73, 22], ⟨467, true, (118441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [46, 5, 25, 79, 102, 100, 98], ⟨27, true, (108961/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 6, 26, 80, 82, 74, 34], ⟨478, true, (126151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [57, 6, 78, 81, 80, 12, 71], ⟨167, true, (105033/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [57, 71, 1, 3, 42, 31, 94], ⟨237, true, (75699/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [57, 72, 74, 9, 100, 13, 99], ⟨37, true, (188093/1000000)⟩⟩, ⟨.polynomial 27, [14, 7, 83], ⟨13, true, (104027/250000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (104027/250000)⟩, ⟨37, true, (188093/1000000)⟩, ⟨237, true, (75699/500000)⟩, ⟨167, true, (105033/1000000)⟩, ⟨478, true, (126151/1000000)⟩, ⟨27, true, (108961/1000000)⟩, ⟨467, true, (118441/1000000)⟩, ⟨368, true, (12921/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨13, true, (104027/250000)⟩, ⟨37, true, (188093/1000000)⟩, ⟨237, true, (75699/500000)⟩, ⟨167, true, (105033/1000000)⟩, ⟨478, true, (126151/1000000)⟩, ⟨27, true, (108961/1000000)⟩, ⟨467, true, (118441/1000000)⟩, ⟨368, true, (12921/125000)⟩, ⟨16, true, (66339/500000)⟩, ⟨679, true, (67111/500000)⟩, ⟨579, true, (45521/250000)⟩, ⟨567, true, (21517/125000)⟩, ⟨57, true, (257257/1000000)⟩, ⟨267, true, (72483/500000)⟩, ⟨246, true, (122459/500000)⟩, ⟨156, true, (19043/100000)⟩, ⟨259, true, (458921/1000000)⟩, ⟨239, true, (57009/125000)⟩, ⟨123, true, (192683/500000)⟩, ⟨59, true, (383689/1000000)⟩, ⟨469, true, (218231/1000000)⟩, ⟨369, true, (167047/1000000)⟩, ⟨126, true, (96341/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 26, 32, 33, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [66, 8, 15], ⟨15, true, (104027/250000)⟩⟩, ⟨.polynomial 29, [3, 62, 56], ⟨234, true, (168699/500000)⟩⟩, ⟨.polynomial 30, [16, 61, 22], ⟨249, true, (556149/1000000)⟩⟩, ⟨.polynomial 31, [25, 16, 6], ⟨127, true, (17317/50000)⟩⟩, ⟨.polynomial 32, [17, 63, 13], ⟨279, true, (93047/250000)⟩⟩, ⟨.polynomial 3, [57, 54, 15], ⟨359, true, (92021/250000)⟩⟩, ⟨.polynomial 33, [12, 10, 47], ⟨468, true, (42199/125000)⟩⟩, ⟨.polynomial 34, [76, 15, 7, 73, 45], ⟨36, true, (95357/500000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (95357/500000)⟩, ⟨468, true, (42199/125000)⟩, ⟨359, true, (92021/250000)⟩, ⟨279, true, (93047/250000)⟩, ⟨127, true, (17317/50000)⟩, ⟨249, true, (556149/1000000)⟩, ⟨234, true, (168699/500000)⟩, ⟨15, true, (104027/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [26, 62, 72, 65, 43], ⟨138, true, (133979/1000000)⟩⟩, ⟨.polynomial 36, [8, 60, 17, 62, 48], ⟨156, true, (95357/500000)⟩⟩, ⟨.polynomial 9, [31, 83, 69, 79, 27, 76, 46], ⟨236, true, (204783/1000000)⟩⟩, ⟨.polynomial 37, [53, 84, 70, 10, 71, 77, 47], ⟨126, true, (98427/1000000)⟩⟩, ⟨.polynomial 10, [63, 31, 54, 81, 37, 78, 50], ⟨369, true, (170201/1000000)⟩⟩, ⟨.polynomial 38, [54, 82, 63, 79, 20, 25, 50], ⟨367, true, (109919/1000000)⟩⟩, ⟨.polynomial 39, [72, 10, 62, 16, 67, 75, 43], ⟨257, true, (139847/1000000)⟩⟩, ⟨.polynomial 14, [72, 74, 66, 12, 71, 75, 47], ⟨146, true, (179687/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (179687/1000000)⟩, ⟨257, true, (139847/1000000)⟩, ⟨367, true, (109919/1000000)⟩, ⟨369, true, (170201/1000000)⟩, ⟨126, true, (98427/1000000)⟩, ⟨236, true, (204783/1000000)⟩, ⟨156, true, (95357/500000)⟩, ⟨138, true, (133979/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [78, 68, 12, 74, 77, 69, 50], ⟨147, true, (21927/100000)⟩⟩, ⟨.polynomial 17, [90, 68, 83, 35, 88, 70, 56], ⟨256, true, (173571/1000000)⟩⟩, ⟨.polynomial 40, [89, 43, 77, 18, 88, 69, 51], ⟨69, true, (96553/1000000)⟩⟩, ⟨.polynomial 18, [33, 44, 78, 76, 16, 70, 52], ⟨469, true, (55019/250000)⟩⟩, ⟨.polynomial 19, [2, 45, 79, 73, 36, 71, 53], ⟨569, true, (201209/1000000)⟩⟩, ⟨.polynomial 41, [13, 29, 72], ⟨13, true, (52049/125000)⟩⟩, ⟨.polynomial 42, [88, 30, 12], ⟨15, true, (52049/125000)⟩⟩, ⟨.polynomial 22, [89, 4, 2], ⟨59, true, (195381/500000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (195381/500000)⟩, ⟨15, true, (52049/125000)⟩, ⟨13, true, (52049/125000)⟩, ⟨569, true, (201209/1000000)⟩, ⟨469, true, (55019/250000)⟩, ⟨69, true, (96553/1000000)⟩, ⟨256, true, (173571/1000000)⟩, ⟨147, true, (21927/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [13, 12, 75], ⟨123, true, (39621/100000)⟩⟩, ⟨.polynomial 24, [14, 84, 12], ⟨239, true, (29249/62500)⟩⟩, ⟨.polynomial 45, [40, 85, 6], ⟨249, true, (278997/500000)⟩⟩, ⟨.polynomial 25, [9, 86, 6], ⟨259, true, (23389/50000)⟩⟩, ⟨.polynomial 44, [80, 14, 39], ⟨356, true, (75011/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 81, 41, 30, 94, 54, 73], ⟨179, true, (57383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [69, 81, 38, 22, 7, 83], ⟨156, true, (95377/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [69, 0, 39, 97, 100, 9], ⟨36, true, (95377/500000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (95377/500000)⟩, ⟨156, true, (95377/500000)⟩, ⟨179, true, (57383/500000)⟩, ⟨356, true, (75011/200000)⟩, ⟨259, true, (23389/50000)⟩, ⟨249, true, (278997/500000)⟩, ⟨239, true, (29249/62500)⟩, ⟨123, true, (39621/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [68, 11, 13, 98, 37, 17, 27], ⟨267, true, (150571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [68, 88, 94, 35, 106, 102, 100], ⟨57, true, (257453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 89, 95, 36, 16, 5, 58], ⟨567, true, (43407/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 90, 96, 37, 7, 29, 80], ⟨579, true, (184573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 87, 24, 25, 31, 85, 6], ⟨679, true, (69547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [69, 24, 96, 26, 109, 15, 102], ⟨16, true, (132941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 22, 26, 52, 102, 92, 29], ⟨368, true, (2089/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [69, 8, 27, 21, 100, 86, 22], ⟨467, true, (749/6250)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (749/6250)⟩, ⟨368, true, (2089/20000)⟩, ⟨16, true, (132941/1000000)⟩, ⟨679, true, (69547/500000)⟩, ⟨579, true, (184573/1000000)⟩, ⟨567, true, (43407/250000)⟩, ⟨57, true, (257453/1000000)⟩, ⟨267, true, (150571/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨467, true, (749/6250)⟩, ⟨368, true, (2089/20000)⟩, ⟨16, true, (132941/1000000)⟩, ⟨679, true, (69547/500000)⟩, ⟨579, true, (184573/1000000)⟩, ⟨567, true, (43407/250000)⟩, ⟨57, true, (257453/1000000)⟩, ⟨267, true, (150571/1000000)⟩, ⟨36, true, (95377/500000)⟩, ⟨156, true, (95377/500000)⟩, ⟨259, true, (23389/50000)⟩, ⟨249, true, (278997/500000)⟩, ⟨239, true, (29249/62500)⟩, ⟨123, true, (39621/100000)⟩, ⟨59, true, (195381/500000)⟩, ⟨367, true, (109919/1000000)⟩, ⟨369, true, (170201/1000000)⟩, ⟨126, true, (98427/1000000)⟩, ⟨236, true, (204783/1000000)⟩, ⟨468, true, (42199/125000)⟩, ⟨234, true, (168699/500000)⟩, ⟨246, true, (122459/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 26, 27, 28, 29, 33, 38, 54, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [22, 5, 15, 51, 74, 72, 70], ⟨27, true, (54527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [23, 6, 16, 52, 54, 46, 20], ⟨478, true, (25493/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [29, 6, 50, 53, 52, 11, 43], ⟨167, true, (105073/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [29, 43, 1, 3, 23, 21, 66], ⟨237, true, (155677/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [29, 44, 46, 9, 72, 12, 71], ⟨37, true, (188139/1000000)⟩⟩, ⟨.polynomial 27, [13, 7, 55], ⟨13, true, (83339/200000)⟩⟩, ⟨.polynomial 28, [71, 8, 15], ⟨15, true, (83339/200000)⟩⟩, ⟨.polynomial 29, [3, 67, 61], ⟨234, true, (341677/1000000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (341677/1000000)⟩, ⟨15, true, (83339/200000)⟩, ⟨13, true, (83339/200000)⟩, ⟨37, true, (188139/1000000)⟩, ⟨237, true, (155677/1000000)⟩, ⟨167, true, (105073/1000000)⟩, ⟨478, true, (25493/200000)⟩, ⟨27, true, (54527/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [25, 15, 5], ⟨127, true, (354071/1000000)⟩⟩, ⟨.polynomial 32, [16, 67, 12], ⟨279, true, (76533/200000)⟩⟩, ⟨.polynomial 3, [61, 58, 14], ⟨359, true, (370573/1000000)⟩⟩, ⟨.polynomial 33, [11, 9, 51], ⟨468, true, (68061/200000)⟩⟩, ⟨.polynomial 34, [80, 14, 6, 77, 49], ⟨36, true, (95529/500000)⟩⟩, ⟨.polynomial 5, [26, 66, 76, 69, 47], ⟨138, true, (135507/1000000)⟩⟩, ⟨.polynomial 36, [7, 64, 16, 66, 52], ⟨156, true, (95529/500000)⟩⟩, ⟨.polynomial 9, [31, 87, 73, 83, 27, 80, 50], ⟨236, true, (207367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (207367/1000000)⟩, ⟨156, true, (95529/500000)⟩, ⟨138, true, (135507/1000000)⟩, ⟨36, true, (95529/500000)⟩, ⟨468, true, (68061/200000)⟩, ⟨359, true, (370573/1000000)⟩, ⟨279, true, (76533/200000)⟩, ⟨127, true, (354071/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [57, 88, 74, 9, 75, 81, 51], ⟨126, true, (9851/100000)⟩⟩, ⟨.polynomial 10, [67, 31, 58, 85, 41, 82, 54], ⟨369, true, (85599/500000)⟩⟩, ⟨.polynomial 38, [58, 86, 67, 83, 19, 24, 54], ⟨367, true, (5513/50000)⟩⟩, ⟨.polynomial 39, [76, 10, 66, 15, 71, 79, 47], ⟨257, true, (7077/50000)⟩⟩, ⟨.polynomial 14, [76, 78, 70, 31, 75, 79, 51], ⟨146, true, (35983/200000)⟩⟩, ⟨.polynomial 16, [82, 72, 12, 78, 81, 73, 54], ⟨147, true, (110269/500000)⟩⟩, ⟨.polynomial 17, [94, 72, 87, 35, 92, 74, 60], ⟨256, true, (175099/1000000)⟩⟩, ⟨.polynomial 40, [93, 47, 81, 17, 92, 73, 55], ⟨69, true, (24159/250000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (24159/250000)⟩, ⟨256, true, (175099/1000000)⟩, ⟨147, true, (110269/500000)⟩, ⟨146, true, (35983/200000)⟩, ⟨257, true, (7077/50000)⟩, ⟨367, true, (5513/50000)⟩, ⟨369, true, (85599/500000)⟩, ⟨126, true, (9851/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [45, 48, 82, 80, 35, 74, 56], ⟨469, true, (13771/62500)⟩⟩, ⟨.polynomial 19, [2, 49, 83, 77, 35, 75, 57], ⟨569, true, (50711/250000)⟩⟩, ⟨.polynomial 41, [13, 28, 76], ⟨13, true, (416999/1000000)⟩⟩, ⟨.polynomial 42, [92, 29, 12], ⟨15, true, (416999/1000000)⟩⟩, ⟨.polynomial 22, [93, 4, 2], ⟨59, true, (2453/6250)⟩⟩, ⟨.polynomial 43, [13, 12, 79], ⟨123, true, (398877/1000000)⟩⟩, ⟨.polynomial 24, [14, 88, 12], ⟨239, true, (94313/200000)⟩⟩, ⟨.polynomial 25, [8, 89, 5], ⟨259, true, (470943/1000000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (470943/1000000)⟩, ⟨239, true, (94313/200000)⟩, ⟨123, true, (398877/1000000)⟩, ⟨59, true, (2453/6250)⟩, ⟨15, true, (416999/1000000)⟩, ⟨13, true, (416999/1000000)⟩, ⟨569, true, (50711/250000)⟩, ⟨469, true, (13771/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [83, 13, 37], ⟨356, true, (47111/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 84, 39, 28, 97, 57, 76], ⟨179, true, (57391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [72, 84, 36, 21, 6, 86], ⟨156, true, (191101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [72, 0, 37, 100, 103, 8], ⟨36, true, (191101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 1, 38, 101, 109, 98, 97], ⟨246, true, (244921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [72, 11, 13, 102, 36, 17, 27], ⟨267, true, (30473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 92, 98, 34, 110, 106, 104], ⟨57, true, (128757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [73, 93, 99, 35, 16, 6, 62], ⟨567, true, (87051/500000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (87051/500000)⟩, ⟨57, true, (128757/500000)⟩, ⟨267, true, (30473/200000)⟩, ⟨246, true, (244921/1000000)⟩, ⟨36, true, (191101/1000000)⟩, ⟨156, true, (191101/1000000)⟩, ⟨179, true, (57391/500000)⟩, ⟨356, true, (47111/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨567, true, (87051/500000)⟩, ⟨57, true, (128757/500000)⟩, ⟨267, true, (30473/200000)⟩, ⟨246, true, (244921/1000000)⟩, ⟨36, true, (191101/1000000)⟩, ⟨156, true, (191101/1000000)⟩, ⟨179, true, (57391/500000)⟩, ⟨259, true, (470943/1000000)⟩, ⟨239, true, (94313/200000)⟩, ⟨123, true, (398877/1000000)⟩, ⟨59, true, (2453/6250)⟩, ⟨13, true, (416999/1000000)⟩, ⟨469, true, (13771/62500)⟩, ⟨256, true, (175099/1000000)⟩, ⟨147, true, (110269/500000)⟩, ⟨146, true, (35983/200000)⟩, ⟨367, true, (5513/50000)⟩, ⟨369, true, (85599/500000)⟩, ⟨126, true, (9851/100000)⟩, ⟨236, true, (207367/1000000)⟩, ⟨138, true, (135507/1000000)⟩, ⟨468, true, (68061/200000)⟩, ⟨359, true, (370573/1000000)⟩, ⟨279, true, (76533/200000)⟩, ⟨234, true, (341677/1000000)⟩, ⟨237, true, (155677/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 32, 36, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [38, 58, 64, 25, 7, 22, 48], ⟨579, true, (185369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [37, 55, 19, 20, 24, 53, 7], ⟨679, true, (7033/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [37, 19, 64, 21, 77, 13, 70], ⟨16, true, (16627/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [37, 18, 21, 6, 70, 60, 23], ⟨368, true, (104877/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [37, 9, 22, 17, 68, 54, 18], ⟨467, true, (30087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [31, 5, 21, 60, 83, 81, 79], ⟨27, true, (6819/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 6, 22, 61, 63, 55, 27], ⟨478, true, (15981/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [38, 6, 59, 62, 61, 12, 52], ⟨167, true, (26279/250000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (26279/250000)⟩, ⟨478, true, (15981/125000)⟩, ⟨27, true, (6819/62500)⟩, ⟨467, true, (30087/250000)⟩, ⟨368, true, (104877/1000000)⟩, ⟨16, true, (16627/125000)⟩, ⟨679, true, (7033/50000)⟩, ⟨579, true, (185369/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [38, 52, 1, 3, 32, 27, 75], ⟨237, true, (19623/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [38, 53, 55, 9, 81, 13, 80], ⟨37, true, (188189/1000000)⟩⟩, ⟨.polynomial 27, [14, 7, 64], ⟨13, true, (417117/1000000)⟩⟩, ⟨.polynomial 28, [80, 8, 16], ⟨15, true, (417117/1000000)⟩⟩, ⟨.polynomial 29, [3, 76, 70], ⟨234, true, (42873/125000)⟩⟩, ⟨.polynomial 30, [16, 75, 25], ⟨249, true, (558257/1000000)⟩⟩, ⟨.polynomial 31, [32, 16, 6], ⟨127, true, (355991/1000000)⟩⟩, ⟨.polynomial 32, [17, 77, 13], ⟨279, true, (15441/40000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (15441/40000)⟩, ⟨127, true, (355991/1000000)⟩, ⟨249, true, (558257/1000000)⟩, ⟨234, true, (42873/125000)⟩, ⟨15, true, (417117/1000000)⟩, ⟨13, true, (417117/1000000)⟩, ⟨37, true, (188189/1000000)⟩, ⟨237, true, (19623/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [71, 68, 15], ⟨359, true, (371369/1000000)⟩⟩, ⟨.polynomial 33, [12, 10, 61], ⟨468, true, (85299/250000)⟩⟩, ⟨.polynomial 34, [90, 15, 7, 87, 59], ⟨36, true, (23899/125000)⟩⟩, ⟨.polynomial 5, [28, 76, 86, 79, 57], ⟨138, true, (135883/1000000)⟩⟩, ⟨.polynomial 36, [8, 74, 17, 76, 62], ⟨156, true, (23899/125000)⟩⟩, ⟨.polynomial 9, [38, 97, 83, 93, 29, 90, 60], ⟨236, true, (104079/500000)⟩⟩, ⟨.polynomial 37, [67, 98, 84, 10, 85, 91, 61], ⟨126, true, (98569/1000000)⟩⟩, ⟨.polynomial 10, [77, 33, 68, 95, 51, 92, 64], ⟨369, true, (2143/12500)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (2143/12500)⟩, ⟨126, true, (98569/1000000)⟩, ⟨236, true, (104079/500000)⟩, ⟨156, true, (23899/125000)⟩, ⟨138, true, (135883/1000000)⟩, ⟨36, true, (23899/125000)⟩, ⟨468, true, (85299/250000)⟩, ⟨359, true, (371369/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [68, 96, 77, 93, 20, 25, 64], ⟨367, true, (13799/125000)⟩⟩, ⟨.polynomial 39, [86, 10, 76, 16, 81, 89, 57], ⟨257, true, (28399/200000)⟩⟩, ⟨.polynomial 14, [86, 88, 80, 12, 85, 89, 61], ⟨146, true, (44987/250000)⟩⟩, ⟨.polynomial 16, [92, 82, 12, 88, 91, 83, 64], ⟨147, true, (220853/1000000)⟩⟩, ⟨.polynomial 17, [104, 82, 97, 37, 102, 84, 70], ⟨256, true, (7019/40000)⟩⟩, ⟨.polynomial 40, [103, 57, 91, 18, 102, 83, 65], ⟨69, true, (19339/200000)⟩⟩, ⟨.polynomial 18, [33, 58, 92, 90, 16, 84, 66], ⟨469, true, (220373/1000000)⟩⟩, ⟨.polynomial 19, [2, 59, 93, 87, 38, 85, 67], ⟨569, true, (40677/200000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (40677/200000)⟩, ⟨469, true, (220373/1000000)⟩, ⟨69, true, (19339/200000)⟩, ⟨256, true, (7019/40000)⟩, ⟨147, true, (220853/1000000)⟩, ⟨146, true, (44987/250000)⟩, ⟨257, true, (28399/200000)⟩, ⟨367, true, (13799/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨569, true, (40677/200000)⟩, ⟨469, true, (220373/1000000)⟩, ⟨69, true, (19339/200000)⟩, ⟨256, true, (7019/40000)⟩, ⟨147, true, (220853/1000000)⟩, ⟨146, true, (44987/250000)⟩, ⟨257, true, (28399/200000)⟩, ⟨367, true, (13799/125000)⟩, ⟨369, true, (2143/12500)⟩, ⟨126, true, (98569/1000000)⟩, ⟨236, true, (104079/500000)⟩, ⟨156, true, (23899/125000)⟩, ⟨138, true, (135883/1000000)⟩, ⟨36, true, (23899/125000)⟩, ⟨468, true, (85299/250000)⟩, ⟨359, true, (371369/1000000)⟩, ⟨279, true, (15441/40000)⟩, ⟨234, true, (42873/125000)⟩, ⟨37, true, (188189/1000000)⟩, ⟨237, true, (19623/125000)⟩, ⟨27, true, (6819/62500)⟩, ⟨16, true, (16627/125000)⟩, ⟨567, true, (87051/500000)⟩, ⟨57, true, (128757/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 26, 29, 32, 33, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [13, 21, 52], ⟨13, true, (52151/125000)⟩⟩, ⟨.polynomial 42, [68, 22, 12], ⟨15, true, (52151/125000)⟩⟩, ⟨.polynomial 22, [69, 4, 2], ⟨59, true, (9827/25000)⟩⟩, ⟨.polynomial 43, [13, 12, 55], ⟨123, true, (399727/1000000)⟩⟩, ⟨.polynomial 24, [14, 64, 12], ⟨239, true, (236299/500000)⟩⟩, ⟨.polynomial 25, [8, 65, 5], ⟨259, true, (23593/50000)⟩⟩, ⟨.polynomial 44, [59, 13, 28], ⟨356, true, (188747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 60, 30, 25, 73, 33, 52], ⟨179, true, (114787/1000000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (114787/1000000)⟩, ⟨356, true, (188747/500000)⟩, ⟨259, true, (23593/50000)⟩, ⟨239, true, (236299/500000)⟩, ⟨123, true, (399727/1000000)⟩, ⟨59, true, (9827/25000)⟩, ⟨15, true, (52151/125000)⟩, ⟨13, true, (52151/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [48, 60, 29, 21, 6, 62], ⟨156, true, (38241/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [48, 0, 30, 76, 79, 8], ⟨36, true, (38241/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [49, 1, 31, 77, 85, 74, 73], ⟨246, true, (122461/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [48, 11, 13, 78, 31, 17, 27], ⟨267, true, (9559/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [48, 68, 74, 31, 86, 82, 80], ⟨57, true, (257533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 69, 75, 32, 16, 6, 38], ⟨567, true, (1089/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [50, 70, 76, 33, 8, 29, 60], ⟨579, true, (185611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 67, 24, 25, 31, 65, 7], ⟨679, true, (70581/500000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (70581/500000)⟩, ⟨579, true, (185611/1000000)⟩, ⟨567, true, (1089/6250)⟩, ⟨57, true, (257533/1000000)⟩, ⟨267, true, (9559/62500)⟩, ⟨246, true, (122461/500000)⟩, ⟨36, true, (38241/200000)⟩, ⟨156, true, (38241/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 24, 76, 26, 89, 15, 82], ⟨16, true, (66521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 22, 26, 6, 82, 72, 29], ⟨368, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [49, 9, 27, 21, 80, 66, 22], ⟨467, true, (60237/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [43, 5, 26, 72, 95, 93, 91], ⟨27, true, (109123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [44, 6, 27, 73, 75, 67, 34], ⟨478, true, (127973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [50, 6, 71, 74, 73, 12, 64], ⟨167, true, (105129/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [50, 64, 1, 3, 39, 32, 87], ⟨237, true, (78693/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 65, 67, 9, 93, 13, 92], ⟨37, true, (47051/250000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (47051/250000)⟩, ⟨237, true, (78693/500000)⟩, ⟨167, true, (105129/1000000)⟩, ⟨478, true, (127973/1000000)⟩, ⟨27, true, (109123/1000000)⟩, ⟨467, true, (60237/500000)⟩, ⟨368, true, (52491/500000)⟩, ⟨16, true, (66521/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [14, 7, 76], ⟨13, true, (417247/1000000)⟩⟩, ⟨.polynomial 28, [92, 8, 16], ⟨15, true, (417247/1000000)⟩⟩, ⟨.polynomial 29, [3, 88, 82], ⟨234, true, (171693/500000)⟩⟩, ⟨.polynomial 30, [16, 87, 28], ⟨249, true, (111659/200000)⟩⟩, ⟨.polynomial 31, [37, 16, 6], ⟨127, true, (178321/500000)⟩⟩, ⟨.polynomial 32, [17, 89, 13], ⟨279, true, (193553/500000)⟩⟩, ⟨.polynomial 3, [83, 80, 15], ⟨359, true, (371611/1000000)⟩⟩, ⟨.polynomial 33, [12, 10, 73], ⟨468, true, (341447/1000000)⟩⟩]
def state29 : List Endpoint := [⟨468, true, (341447/1000000)⟩, ⟨359, true, (371611/1000000)⟩, ⟨279, true, (193553/500000)⟩, ⟨127, true, (178321/500000)⟩, ⟨249, true, (111659/200000)⟩, ⟨234, true, (171693/500000)⟩, ⟨15, true, (417247/1000000)⟩, ⟨13, true, (417247/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨468, true, (341447/1000000)⟩, ⟨359, true, (371611/1000000)⟩, ⟨279, true, (193553/500000)⟩, ⟨127, true, (178321/500000)⟩, ⟨249, true, (111659/200000)⟩, ⟨234, true, (171693/500000)⟩, ⟨15, true, (417247/1000000)⟩, ⟨13, true, (417247/1000000)⟩, ⟨37, true, (47051/250000)⟩, ⟨237, true, (78693/500000)⟩, ⟨27, true, (109123/1000000)⟩, ⟨368, true, (52491/500000)⟩, ⟨16, true, (66521/500000)⟩, ⟨567, true, (1089/6250)⟩, ⟨57, true, (257533/1000000)⟩, ⟨246, true, (122461/500000)⟩, ⟨259, true, (23593/50000)⟩, ⟨239, true, (236299/500000)⟩, ⟨123, true, (399727/1000000)⟩, ⟨59, true, (9827/25000)⟩, ⟨369, true, (2143/12500)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨245, true, (11556131299/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (689722441/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 18, 19, 21, 26, 27, 28, 29, 40, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [64, 12, 7, 62, 35], ⟨36, true, (191237/1000000)⟩⟩, ⟨.polynomial 5, [19, 51, 61, 54, 33], ⟨138, true, (68001/500000)⟩⟩, ⟨.polynomial 36, [8, 49, 14, 51, 38], ⟨156, true, (191237/1000000)⟩⟩, ⟨.polynomial 9, [23, 71, 58, 67, 20, 65, 36], ⟨236, true, (208373/1000000)⟩⟩, ⟨.polynomial 37, [43, 72, 59, 10, 60, 66, 37], ⟨126, true, (98587/1000000)⟩⟩, ⟨.polynomial 10, [52, 24, 44, 69, 28, 67, 40], ⟨369, true, (42881/250000)⟩⟩, ⟨.polynomial 38, [44, 70, 52, 68, 17, 20, 40], ⟨367, true, (4417/40000)⟩⟩, ⟨.polynomial 39, [61, 10, 51, 16, 56, 64, 33], ⟨257, true, (142143/1000000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (142143/1000000)⟩, ⟨367, true, (4417/40000)⟩, ⟨369, true, (42881/250000)⟩, ⟨126, true, (98587/1000000)⟩, ⟨236, true, (208373/1000000)⟩, ⟨156, true, (191237/1000000)⟩, ⟨138, true, (68001/500000)⟩, ⟨36, true, (191237/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [61, 63, 55, 12, 60, 64, 37], ⟨146, true, (11247/62500)⟩⟩, ⟨.polynomial 16, [67, 57, 12, 63, 66, 58, 40], ⟨147, true, (1381/6250)⟩⟩, ⟨.polynomial 17, [78, 57, 72, 28, 76, 59, 46], ⟨256, true, (35119/200000)⟩⟩, ⟨.polynomial 40, [77, 34, 66, 18, 76, 58, 41], ⟨69, true, (96713/1000000)⟩⟩, ⟨.polynomial 18, [27, 35, 67, 65, 16, 59, 42], ⟨469, true, (220379/1000000)⟩⟩, ⟨.polynomial 19, [2, 36, 68, 62, 29, 60, 43], ⟨569, true, (25443/125000)⟩⟩, ⟨.polynomial 41, [13, 26, 61], ⟨13, true, (417279/1000000)⟩⟩, ⟨.polynomial 42, [77, 27, 12], ⟨15, true, (417279/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (417279/1000000)⟩, ⟨13, true, (417279/1000000)⟩, ⟨569, true, (25443/125000)⟩, ⟨469, true, (220379/1000000)⟩, ⟨69, true, (96713/1000000)⟩, ⟨256, true, (35119/200000)⟩, ⟨147, true, (1381/6250)⟩, ⟨146, true, (11247/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [78, 4, 2], ⟨59, true, (393257/1000000)⟩⟩, ⟨.polynomial 43, [13, 12, 64], ⟨123, true, (9999/25000)⟩⟩, ⟨.polynomial 24, [14, 73, 12], ⟨239, true, (472897/1000000)⟩⟩, ⟨.polynomial 25, [8, 74, 5], ⟨259, true, (472139/1000000)⟩⟩, ⟨.polynomial 44, [68, 13, 33], ⟨356, true, (75533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 69, 35, 29, 82, 44, 61], ⟨179, true, (114789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [58, 69, 34, 21, 6, 71], ⟨156, true, (191241/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [58, 0, 35, 85, 87, 8], ⟨36, true, (191241/1000000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (191241/1000000)⟩, ⟨156, true, (191241/1000000)⟩, ⟨179, true, (114789/1000000)⟩, ⟨356, true, (75533/200000)⟩, ⟨259, true, (472139/1000000)⟩, ⟨239, true, (472897/1000000)⟩, ⟨123, true, (9999/25000)⟩, ⟨59, true, (393257/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 1, 36, 86, 93, 83, 82], ⟨246, true, (244923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [58, 11, 13, 87, 35, 17, 27], ⟨267, true, (38283/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 77, 83, 35, 94, 90, 89], ⟨57, true, (128769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 78, 84, 36, 16, 6, 49], ⟨567, true, (174281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [60, 79, 85, 37, 8, 29, 69], ⟨579, true, (46421/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 76, 24, 25, 31, 74, 7], ⟨679, true, (70661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 24, 85, 26, 97, 15, 91], ⟨16, true, (133051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 22, 26, 6, 91, 81, 29], ⟨368, true, (13127/125000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (13127/125000)⟩, ⟨16, true, (133051/1000000)⟩, ⟨679, true, (70661/500000)⟩, ⟨579, true, (46421/250000)⟩, ⟨567, true, (174281/1000000)⟩, ⟨57, true, (128769/500000)⟩, ⟨267, true, (38283/250000)⟩, ⟨246, true, (244923/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨368, true, (13127/125000)⟩, ⟨16, true, (133051/1000000)⟩, ⟨679, true, (70661/500000)⟩, ⟨579, true, (46421/250000)⟩, ⟨567, true, (174281/1000000)⟩, ⟨57, true, (128769/500000)⟩, ⟨267, true, (38283/250000)⟩, ⟨246, true, (244923/1000000)⟩, ⟨36, true, (191241/1000000)⟩, ⟨156, true, (191241/1000000)⟩, ⟨179, true, (114789/1000000)⟩, ⟨259, true, (472139/1000000)⟩, ⟨239, true, (472897/1000000)⟩, ⟨123, true, (9999/25000)⟩, ⟨59, true, (393257/1000000)⟩, ⟨469, true, (220379/1000000)⟩, ⟨256, true, (35119/200000)⟩, ⟨147, true, (1381/6250)⟩, ⟨367, true, (4417/40000)⟩, ⟨369, true, (42881/250000)⟩, ⟨126, true, (98587/1000000)⟩, ⟨236, true, (208373/1000000)⟩, ⟨468, true, (341447/1000000)⟩, ⟨234, true, (171693/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (166640601927/500000000000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 21, 22, 25, 26, 27, 28, 32, 37, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [30, 9, 20, 16, 59, 45, 17], ⟨467, true, (30129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [25, 5, 19, 51, 71, 70, 68], ⟨27, true, (13641/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [26, 6, 20, 52, 54, 46, 24], ⟨478, true, (128009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [31, 6, 50, 53, 52, 12, 44], ⟨167, true, (105133/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [31, 44, 1, 3, 27, 25, 65], ⟨237, true, (157503/1000000)⟩⟩, ⟨.polynomial 27, [13, 6, 54], ⟨13, true, (104323/250000)⟩⟩, ⟨.polynomial 28, [69, 7, 15], ⟨15, true, (104323/250000)⟩⟩, ⟨.polynomial 29, [2, 66, 60], ⟨234, true, (343503/1000000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (343503/1000000)⟩, ⟨15, true, (104323/250000)⟩, ⟨13, true, (104323/250000)⟩, ⟨237, true, (157503/1000000)⟩, ⟨167, true, (105133/1000000)⟩, ⟨478, true, (128009/1000000)⟩, ⟨27, true, (13641/125000)⟩, ⟨467, true, (30129/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [15, 65, 23], ⟨249, true, (279151/500000)⟩⟩, ⟨.polynomial 31, [29, 15, 5], ⟨127, true, (89213/250000)⟩⟩, ⟨.polynomial 32, [16, 67, 12], ⟨279, true, (193727/500000)⟩⟩, ⟨.polynomial 3, [61, 58, 14], ⟨359, true, (92921/250000)⟩⟩, ⟨.polynomial 33, [11, 9, 52], ⟨468, true, (13661/40000)⟩⟩, ⟨.polynomial 34, [78, 14, 7, 76, 51], ⟨36, true, (47813/250000)⟩⟩, ⟨.polynomial 5, [27, 66, 75, 69, 49], ⟨138, true, (27207/200000)⟩⟩, ⟨.polynomial 36, [8, 64, 16, 66, 54], ⟨156, true, (47813/250000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (47813/250000)⟩, ⟨138, true, (27207/200000)⟩, ⟨36, true, (47813/250000)⟩, ⟨468, true, (13661/40000)⟩, ⟨359, true, (92921/250000)⟩, ⟨279, true, (193727/500000)⟩, ⟨127, true, (89213/250000)⟩, ⟨249, true, (279151/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [35, 85, 73, 81, 28, 79, 52], ⟨236, true, (208439/1000000)⟩⟩, ⟨.polynomial 37, [58, 86, 74, 10, 75, 80, 53], ⟨126, true, (49297/500000)⟩⟩, ⟨.polynomial 10, [67, 32, 59, 83, 44, 81, 56], ⟨369, true, (171549/1000000)⟩⟩, ⟨.polynomial 38, [59, 84, 67, 82, 19, 24, 56], ⟨367, true, (27609/250000)⟩⟩, ⟨.polynomial 39, [76, 10, 66, 15, 71, 79, 49], ⟨257, true, (142189/1000000)⟩⟩, ⟨.polynomial 14, [76, 78, 70, 12, 75, 79, 53], ⟨146, true, (179953/1000000)⟩⟩, ⟨.polynomial 16, [82, 72, 12, 78, 81, 73, 56], ⟨147, true, (110497/500000)⟩⟩, ⟨.polynomial 17, [92, 72, 86, 36, 90, 74, 62], ⟨256, true, (175627/1000000)⟩⟩]
def state36 : List Endpoint := [⟨256, true, (175627/1000000)⟩, ⟨147, true, (110497/500000)⟩, ⟨146, true, (179953/1000000)⟩, ⟨257, true, (142189/1000000)⟩, ⟨367, true, (27609/250000)⟩, ⟨369, true, (171549/1000000)⟩, ⟨126, true, (49297/500000)⟩, ⟨236, true, (208439/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [91, 50, 81, 18, 90, 73, 57], ⟨69, true, (1209/12500)⟩⟩, ⟨.polynomial 19, [1, 51, 82, 76, 36, 74, 58], ⟨569, true, (25449/125000)⟩⟩, ⟨.polynomial 41, [12, 27, 75], ⟨13, true, (417303/1000000)⟩⟩, ⟨.polynomial 42, [90, 28, 11], ⟨15, true, (417303/1000000)⟩⟩, ⟨.polynomial 22, [91, 3, 2], ⟨59, true, (12291/31250)⟩⟩, ⟨.polynomial 43, [12, 11, 78], ⟨123, true, (400033/1000000)⟩⟩, ⟨.polynomial 24, [13, 87, 11], ⟨239, true, (118247/250000)⟩⟩, ⟨.polynomial 25, [7, 88, 5], ⟨259, true, (472219/1000000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (472219/1000000)⟩, ⟨239, true, (118247/250000)⟩, ⟨123, true, (400033/1000000)⟩, ⟨59, true, (12291/31250)⟩, ⟨15, true, (417303/1000000)⟩, ⟨13, true, (417303/1000000)⟩, ⟨569, true, (25449/125000)⟩, ⟨69, true, (1209/12500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [82, 12, 36], ⟨356, true, (377717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [72, 82, 34, 19, 5, 84], ⟨156, true, (191253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [72, 0, 35, 97, 99, 7], ⟨36, true, (191253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [71, 9, 10, 98, 33, 14, 24], ⟨267, true, (19149/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 89, 95, 31, 105, 101, 100], ⟨57, true, (12877/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [72, 90, 96, 32, 13, 4, 62], ⟨567, true, (174293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [73, 91, 97, 33, 6, 26, 81], ⟨579, true, (37141/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 88, 21, 22, 28, 86, 49], ⟨679, true, (141373/1000000)⟩⟩]
def state38 : List Endpoint := [⟨679, true, (141373/1000000)⟩, ⟨579, true, (37141/200000)⟩, ⟨567, true, (174293/1000000)⟩, ⟨57, true, (12877/50000)⟩, ⟨267, true, (19149/125000)⟩, ⟨36, true, (191253/1000000)⟩, ⟨156, true, (191253/1000000)⟩, ⟨356, true, (377717/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨679, true, (141373/1000000)⟩, ⟨579, true, (37141/200000)⟩, ⟨567, true, (174293/1000000)⟩, ⟨57, true, (12877/50000)⟩, ⟨267, true, (19149/125000)⟩, ⟨36, true, (191253/1000000)⟩, ⟨156, true, (191253/1000000)⟩, ⟨259, true, (472219/1000000)⟩, ⟨239, true, (118247/250000)⟩, ⟨123, true, (400033/1000000)⟩, ⟨59, true, (12291/31250)⟩, ⟨13, true, (417303/1000000)⟩, ⟨256, true, (175627/1000000)⟩, ⟨147, true, (110497/500000)⟩, ⟨146, true, (179953/1000000)⟩, ⟨367, true, (27609/250000)⟩, ⟨369, true, (171549/1000000)⟩, ⟨126, true, (49297/500000)⟩, ⟨236, true, (208439/1000000)⟩, ⟨138, true, (27207/200000)⟩, ⟨468, true, (13661/40000)⟩, ⟨234, true, (343503/1000000)⟩, ⟨246, true, (244923/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (141925221/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (6396757/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 16, 17, 18, 20, 21, 22, 23, 25, 27, 32, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 16, 54, 18, 64, 11, 59], ⟨16, true, (133053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [31, 15, 18, 23, 59, 51, 20], ⟨368, true, (4201/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [31, 8, 19, 14, 58, 45, 15], ⟨467, true, (7533/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [26, 5, 18, 51, 69, 68, 66], ⟨27, true, (10913/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [27, 6, 19, 52, 54, 46, 24], ⟨478, true, (6401/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [32, 6, 50, 53, 52, 11, 45], ⟨167, true, (21027/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [32, 45, 1, 3, 27, 24, 64], ⟨237, true, (78769/500000)⟩⟩, ⟨.polynomial 27, [12, 6, 54], ⟨13, true, (208653/500000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (208653/500000)⟩, ⟨237, true, (78769/500000)⟩, ⟨167, true, (21027/200000)⟩, ⟨478, true, (6401/50000)⟩, ⟨27, true, (10913/100000)⟩, ⟨467, true, (7533/62500)⟩, ⟨368, true, (4201/40000)⟩, ⟨16, true, (133053/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [68, 7, 14], ⟨15, true, (208653/500000)⟩⟩, ⟨.polynomial 29, [2, 65, 60], ⟨234, true, (171769/500000)⟩⟩, ⟨.polynomial 31, [27, 14, 4], ⟨127, true, (356921/1000000)⟩⟩, ⟨.polynomial 32, [15, 65, 11], ⟨279, true, (77513/200000)⟩⟩, ⟨.polynomial 33, [9, 7, 51], ⟨468, true, (85387/250000)⟩⟩, ⟨.polynomial 34, [74, 12, 5, 73, 50], ⟨36, true, (23907/125000)⟩⟩, ⟨.polynomial 5, [23, 64, 72, 66, 48], ⟨138, true, (27209/200000)⟩⟩, ⟨.polynomial 36, [6, 62, 14, 64, 53], ⟨156, true, (23907/125000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (23907/125000)⟩, ⟨138, true, (27209/200000)⟩, ⟨36, true, (23907/125000)⟩, ⟨468, true, (85387/250000)⟩, ⟨279, true, (77513/200000)⟩, ⟨127, true, (356921/1000000)⟩, ⟨234, true, (171769/500000)⟩, ⟨15, true, (208653/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 9, [32, 81, 70, 77, 24, 76, 51], ⟨236, true, (208459/1000000)⟩⟩, ⟨.polynomial 37, [57, 82, 71, 8, 72, 77, 52], ⟨126, true, (24649/250000)⟩⟩, ⟨.polynomial 10, [65, 28, 58, 79, 43, 78, 55], ⟨369, true, (171557/1000000)⟩⟩, ⟨.polynomial 38, [58, 80, 65, 79, 17, 22, 55], ⟨367, true, (110439/1000000)⟩⟩, ⟨.polynomial 39, [73, 9, 64, 13, 69, 76, 48], ⟨257, true, (35551/250000)⟩⟩, ⟨.polynomial 16, [78, 69, 10, 74, 77, 70, 54], ⟨147, true, (110503/500000)⟩⟩, ⟨.polynomial 17, [87, 69, 82, 31, 85, 71, 60], ⟨256, true, (87819/500000)⟩⟩, ⟨.polynomial 40, [86, 48, 77, 15, 85, 70, 55], ⟨69, true, (48361/500000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (48361/500000)⟩, ⟨256, true, (87819/500000)⟩, ⟨147, true, (110503/500000)⟩, ⟨257, true, (35551/250000)⟩, ⟨367, true, (110439/1000000)⟩, ⟨369, true, (171557/1000000)⟩, ⟨126, true, (24649/250000)⟩, ⟨236, true, (208459/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨69, true, (48361/500000)⟩, ⟨256, true, (87819/500000)⟩, ⟨147, true, (110503/500000)⟩, ⟨257, true, (35551/250000)⟩, ⟨367, true, (110439/1000000)⟩, ⟨369, true, (171557/1000000)⟩, ⟨126, true, (24649/250000)⟩, ⟨236, true, (208459/1000000)⟩, ⟨156, true, (23907/125000)⟩, ⟨138, true, (27209/200000)⟩, ⟨36, true, (23907/125000)⟩, ⟨468, true, (85387/250000)⟩, ⟨279, true, (77513/200000)⟩, ⟨234, true, (171769/500000)⟩, ⟨237, true, (78769/500000)⟩, ⟨167, true, (21027/200000)⟩, ⟨27, true, (10913/100000)⟩, ⟨16, true, (133053/1000000)⟩, ⟨567, true, (174293/1000000)⟩, ⟨57, true, (12877/50000)⟩, ⟨259, true, (472219/1000000)⟩, ⟨146, true, (179953/1000000)⟩, ⟨246, true, (244923/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 23, 26, 27, 31, 38, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [1, 25, 47, 43, 20, 41, 30], ⟨569, true, (101803/500000)⟩⟩, ⟨.polynomial 41, [11, 18, 42], ⟨13, true, (417309/1000000)⟩⟩, ⟨.polynomial 43, [9, 8, 43], ⟨123, true, (80011/200000)⟩⟩, ⟨.polynomial 44, [45, 7, 21], ⟨356, true, (94433/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [37, 3, 4, 56, 20, 7, 16], ⟨267, true, (153211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [37, 50, 53, 19, 6, 1, 29], ⟨567, true, (174297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [35, 11, 53, 13, 61, 4, 57], ⟨16, true, (66527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [35, 28, 13, 29, 57, 51, 16], ⟨368, true, (26257/250000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (26257/250000)⟩, ⟨16, true, (66527/500000)⟩, ⟨567, true, (174297/1000000)⟩, ⟨267, true, (153211/1000000)⟩, ⟨356, true, (94433/250000)⟩, ⟨123, true, (80011/200000)⟩, ⟨13, true, (417309/1000000)⟩, ⟨569, true, (101803/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [35, 16, 14, 9, 56, 47, 10], ⟨467, true, (120533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 3, 13, 51, 53, 47, 20], ⟨478, true, (128023/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [36, 46, 0, 1, 23, 17, 60], ⟨237, true, (39387/250000)⟩⟩, ⟨.polynomial 28, [63, 4, 19], ⟨15, true, (41731/100000)⟩⟩, ⟨.polynomial 31, [18, 7, 27], ⟨127, true, (178471/500000)⟩⟩, ⟨.polynomial 33, [4, 3, 49], ⟨468, true, (85389/250000)⟩⟩, ⟨.polynomial 36, [2, 55, 7, 57, 49], ⟨156, true, (191257/1000000)⟩⟩, ⟨.polynomial 38, [51, 68, 55, 67, 7, 34, 49], ⟨367, true, (2761/25000)⟩⟩]
def state43 : List Endpoint := [⟨367, true, (2761/25000)⟩, ⟨156, true, (191257/1000000)⟩, ⟨468, true, (85389/250000)⟩, ⟨127, true, (178471/500000)⟩, ⟨15, true, (41731/100000)⟩, ⟨237, true, (39387/250000)⟩, ⟨478, true, (128023/1000000)⟩, ⟨467, true, (120533/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨367, true, (2761/25000)⟩, ⟨156, true, (191257/1000000)⟩, ⟨468, true, (85389/250000)⟩, ⟨127, true, (178471/500000)⟩, ⟨237, true, (39387/250000)⟩, ⟨567, true, (174297/1000000)⟩, ⟨123, true, (80011/200000)⟩, ⟨126, true, (24649/250000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨125, false, (51444868701/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (131679170601/200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 10, 13, 22, 39, 40, 43, 47, 48, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 70, 72] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [26, 19, 3, 23, 25, 20, 11], ⟨147, true, (221009/1000000)⟩⟩, ⟨.polynomial 17, [30, 19, 28, 7, 29, 21, 14], ⟨256, true, (175641/1000000)⟩⟩, ⟨.polynomial 44, [21, 2, 7], ⟨356, true, (377737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [15, 25, 28, 7, 1, 0, 12], ⟨567, true, (87149/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [14, 5, 11, 2, 29, 21, 3], ⟨467, true, (60267/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 1, 5, 24, 26, 21, 7], ⟨478, true, (16003/125000)⟩⟩, ⟨.polynomial 33, [1, 0, 20], ⟨468, true, (170779/500000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (170779/500000)⟩, ⟨478, true, (16003/125000)⟩, ⟨467, true, (60267/500000)⟩, ⟨567, true, (87149/500000)⟩, ⟨356, true, (377737/1000000)⟩, ⟨256, true, (175641/1000000)⟩, ⟨147, true, (221009/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-170779/500000),[])]
def factor2 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (170779/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((170779/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((559447/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((524591/1000000),(156699/200000)), ((294981/1000000),(110777/200000)), ((101431/125000),1), ((31/251),(431013/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

def cutGroup0 : List Cut := [⟨0,13,true,(175409/200000)⟩, ⟨1,3,true,(559447/1000000)⟩, ⟨2,1,false,(380603/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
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
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_bounds p hbox hs hstate44


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmppp
