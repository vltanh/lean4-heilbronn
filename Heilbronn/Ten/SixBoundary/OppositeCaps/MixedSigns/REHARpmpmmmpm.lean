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

/-! The scalar contradiction of the HA/RE route Rpmpmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmpm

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

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨689, false, (2061443274332987/3150050000000000)⟩, ⟨369, false, (7800427698737/12550000000000)⟩, ⟨139, false, (1337455811139/2008000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (485825527/1575025000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (2061443274332987/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((2061443274332987/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (7800427698737/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((7800427698737/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1337455811139/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1337455811139/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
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
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [[(1,[39, 479]), (-1,[49, 379]), (-1,[79, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (-1,[479, 28]), (1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(-1,[137, 249]), (1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (-1,[689, 247]), (1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (1,[147, 239]), (-1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 2 3 9
def clause : Clause := [[(-1,[23, 479]), (1,[239, 47]), (-1,[39, 247]), (-1,[29, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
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
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 4 0 3 5 9
def clause : Clause := [[(1,[35, 249]), (-1,[359, 24]), (-1,[59, 234]), (-1,[39, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (-1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 4 0 2 8 9
def clause : Clause := [[(-1,[28, 349]), (1,[289, 34]), (-1,[89, 234]), (-1,[29, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def terms : SignedPoly := earSupportTerms (8,4,5,9,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (1,[68, 569]), (-1,[69, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨9,0,3,4,6⟩
def clause : Clause := [[(1,[39, 469]), (-1,[49, 369]), (-1,[69, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (-1,[457, 28]), (1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(-1,[267, 389]), (-1,[678, 239]), (1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 9 0 3 4 5
def clause : Clause := [[(-1,[34, 569]), (-1,[345, 69]), (-1,[45, 369]), (1,[35, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(1,[156, 79]), (-1,[167, 59]), (-1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(1,[236, 169]), (-1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 9 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    signed_clause hs C94.terms (by simpa [C94.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 54, 43], ⟨236, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [83, 70, 79, 78, 20], ⟨25, true, (26147/125000)⟩⟩, ⟨.polynomial 2, [84, 65, 80, 78, 21], ⟨28, true, (54477/500000)⟩⟩, ⟨.polynomial 3, [80, 68, 78, 74, 16], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 4, [75, 67, 74, 69, 17], ⟨68, true, (68553/500000)⟩⟩, ⟨.polynomial 5, [63, 56, 61, 59, 10], ⟨246, true, (7969/50000)⟩⟩, ⟨.polynomial 6, [88, 43, 81, 66, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [0, 54, 82, 55, 29], ⟨389, true, (14003/125000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (14003/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨246, true, (7969/50000)⟩, ⟨68, true, (68553/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (54477/500000)⟩, ⟨25, true, (26147/125000)⟩, ⟨236, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 56, 68, 57, 19], ⟨138, true, (114571/1000000)⟩⟩, ⟨.polynomial 9, [58, 47, 56, 51, 11], ⟨347, true, (57367/500000)⟩⟩, ⟨.polynomial 10, [65, 53, 64, 56, 19], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 11, [69, 42, 63, 47, 17], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 12, [85, 40, 75, 47, 26], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [8, 36, 76, 38, 13], ⟨78, true, (118109/1000000)⟩⟩, ⟨.polynomial 14, [89, 48, 83, 61, 30], ⟨359, true, (175227/1000000)⟩⟩, ⟨.polynomial 15, [87, 53, 79, 62, 34], ⟨479, true, (1998/15625)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (1998/15625)⟩, ⟨359, true, (175227/1000000)⟩, ⟨78, true, (118109/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨347, true, (57367/500000)⟩, ⟨138, true, (114571/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 8, 79, 54, 35], ⟨789, true, (23069/200000)⟩⟩, ⟨.polynomial 17, [86, 4, 80, 51, 33], ⟨589, true, (28241/250000)⟩⟩, ⟨.polynomial 18, [77, 86, 54, 98, 76, 89, 24], ⟨46, true, (95183/1000000)⟩⟩, ⟨.polynomial 19, [76, 82, 3, 16, 75, 5, 36], ⟨279, true, (152599/1000000)⟩⟩, ⟨.polynomial 20, [70, 87, 56, 95, 69, 89, 23], ⟨49, true, (140449/500000)⟩⟩, ⟨.polynomial 21, [63, 77, 59, 79, 62, 78, 32], ⟨179, true, (40019/250000)⟩⟩, ⟨.polynomial 22, [47, 78, 5, 16, 46, 79, 29], ⟨679, true, (110633/1000000)⟩⟩, ⟨.polynomial 23, [73, 76, 59, 84, 69, 80, 27], ⟨257, true, (54309/500000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (54309/500000)⟩, ⟨679, true, (110633/1000000)⟩, ⟨179, true, (40019/250000)⟩, ⟨49, true, (140449/500000)⟩, ⟨279, true, (152599/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨589, true, (28241/250000)⟩, ⟨789, true, (23069/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 67, 95, 86, 104, 70, 44], ⟨256, true, (71713/500000)⟩⟩, ⟨.polynomial 25, [6, 66, 90, 74, 4, 68, 45], ⟨469, true, (6203/40000)⟩⟩, ⟨.polynomial 26, [97, 67, 91, 72, 95, 69, 46], ⟨569, true, (30653/200000)⟩⟩, ⟨.polynomial 27, [25, 65, 3, 102, 106, 12, 35], ⟨57, true, (29517/200000)⟩⟩, ⟨.polynomial 28, [94, 20, 53, 103, 23, 66, 29], ⟨78, true, (141117/1000000)⟩⟩, ⟨.polynomial 29, [87, 67, 82, 76, 86, 70, 37], ⟨147, true, (20879/100000)⟩⟩, ⟨.polynomial 30, [63, 22, 55, 77, 62, 68, 31], ⟨478, true, (101547/1000000)⟩⟩, ⟨.polynomial 31, [113, 15, 106, 88, 109, 21, 39], ⟨47, true, (144019/1000000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (144019/1000000)⟩, ⟨478, true, (101547/1000000)⟩, ⟨147, true, (20879/100000)⟩, ⟨78, true, (141117/1000000)⟩, ⟨57, true, (29517/200000)⟩, ⟨569, true, (30653/200000)⟩, ⟨469, true, (6203/40000)⟩, ⟨256, true, (71713/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [25, 9, 24, 98, 107, 57, 44], ⟨367, true, (97791/1000000)⟩⟩, ⟨.polynomial 33, [71, 28, 97, 73, 108, 58, 33], ⟨37, true, (78879/500000)⟩⟩, ⟨.polynomial 34, [30, 53, 99], ⟨369, false, (565093/1000000)⟩⟩, ⟨.polynomial 35, [16, 100, 9], ⟨49, true, (171629/500000)⟩⟩, ⟨.polynomial 36, [4, 7, 5], ⟨48, true, (386683/1000000)⟩⟩, ⟨.polynomial 37, [108, 102, 10], ⟨59, true, (67853/200000)⟩⟩, ⟨.polynomial 38, [10, 9, 67], ⟨58, true, (190851/500000)⟩⟩, ⟨.polynomial 39, [105, 104, 16], ⟨79, true, (296633/1000000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (296633/1000000)⟩, ⟨58, true, (190851/500000)⟩, ⟨59, true, (67853/200000)⟩, ⟨48, true, (386683/1000000)⟩, ⟨49, true, (171629/500000)⟩, ⟨369, false, (565093/1000000)⟩, ⟨37, true, (78879/500000)⟩, ⟨367, true, (97791/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [35, 105, 52], ⟨689, false, (646389/1000000)⟩⟩, ⟨.polynomial 41, [102, 17, 86], ⟨235, true, (147309/500000)⟩⟩, ⟨.polynomial 42, [103, 22, 80], ⟨239, true, (338599/1000000)⟩⟩, ⟨.polynomial 43, [88, 10, 73], ⟨356, true, (283791/1000000)⟩⟩, ⟨.polynomial 44, [86, 82, 22], ⟨139, true, (86519/250000)⟩⟩, ⟨.polynomial 45, [12, 83, 22], ⟨369, true, (18839/62500)⟩⟩, ⟨.polynomial 46, [79, 15, 71], ⟨468, true, (287547/1000000)⟩⟩, ⟨.polynomial 47, [0, 6], ⟨489, true, (52929/500000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (52929/500000)⟩, ⟨468, true, (287547/1000000)⟩, ⟨369, true, (18839/62500)⟩, ⟨139, true, (86519/250000)⟩, ⟨356, true, (283791/1000000)⟩, ⟨239, true, (338599/1000000)⟩, ⟨235, true, (147309/500000)⟩, ⟨689, false, (646389/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨489, true, (52929/500000)⟩, ⟨369, true, (18839/62500)⟩, ⟨139, true, (86519/250000)⟩, ⟨356, true, (283791/1000000)⟩, ⟨239, true, (338599/1000000)⟩, ⟨235, true, (147309/500000)⟩, ⟨79, true, (296633/1000000)⟩, ⟨58, true, (190851/500000)⟩, ⟨59, true, (67853/200000)⟩, ⟨48, true, (386683/1000000)⟩, ⟨49, true, (171629/500000)⟩, ⟨369, false, (565093/1000000)⟩, ⟨37, true, (78879/500000)⟩, ⟨367, true, (97791/1000000)⟩, ⟨47, true, (144019/1000000)⟩, ⟨147, true, (20879/100000)⟩, ⟨78, true, (141117/1000000)⟩, ⟨569, true, (30653/200000)⟩, ⟨256, true, (71713/500000)⟩, ⟨257, true, (54309/500000)⟩, ⟨279, true, (152599/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨589, true, (28241/250000)⟩, ⟨359, true, (175227/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨347, true, (57367/500000)⟩, ⟨138, true, (114571/1000000)⟩, ⟨389, true, (14003/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (172429/1000000)⟩, ⟨25, true, (26147/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨139, false, (1337455811139/2008000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 28, 29, 30, 33, 36, 37, 38, 39, 40, 41, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 79, 82, 83, 84, 86, 87, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 111, 113, 115, 116, 119, 122, 123, 125, 126, 127, 128, 129, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 63, 81, 30, 83, 69, 59], ⟨456, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 64, 82, 31, 11, 67, 25], ⟨469, true, (40797/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 62, 8, 14, 85, 71, 59], ⟨457, true, (28249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [52, 63, 9, 15, 12, 70, 3], ⟨478, true, (16041/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [53, 64, 10, 16, 11, 68, 26], ⟨578, true, (807/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [54, 65, 11, 17, 83, 33], ⟨789, true, (117723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 31, 87, 88, 93, 25, 78], ⟨267, true, (12141/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 32, 88, 89, 21, 4, 22], ⟨467, true, (132341/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (132341/1000000)⟩, ⟨267, true, (12141/100000)⟩, ⟨789, true, (117723/1000000)⟩, ⟨578, true, (807/6250)⟩, ⟨478, true, (16041/125000)⟩, ⟨457, true, (28249/250000)⟩, ⟨469, true, (40797/250000)⟩, ⟨456, true, (130659/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [51, 25, 87, 90, 98, 13, 12], ⟨236, true, (156017/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [52, 26, 88, 91, 51, 31], ⟨689, false, (613561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 4, 16, 26, 100, 87, 14], ⟨237, true, (132541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [52, 37, 85, 0, 42, 96, 94], ⟨57, true, (230419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 38, 86, 1, 100, 42, 33], ⟨67, true, (10463/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [54, 39, 87, 2, 99, 97, 23], ⟨79, true, (175191/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [55, 40, 88, 3, 32, 17, 13], ⟨567, true, (19307/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [56, 41, 89, 4, 86, 17, 39], ⟨179, true, (168147/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (168147/1000000)⟩, ⟨567, true, (19307/125000)⟩, ⟨79, true, (175191/500000)⟩, ⟨67, true, (10463/100000)⟩, ⟨57, true, (230419/1000000)⟩, ⟨237, true, (132541/1000000)⟩, ⟨689, false, (613561/1000000)⟩, ⟨236, true, (156017/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [57, 42, 90, 5, 86, 17, 14], ⟨679, true, (8529/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [53, 71, 87, 90, 94, 44, 45], ⟨368, true, (100549/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 3,5, false⟩, [51, 2, 78, 80, 83, 41], ⟨357, true, (49211/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [30, 2, 79, 32, 109, 107, 105], ⟨27, true, (125187/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 14, 3, 73, 50, 49, 104], ⟨37, true, (202093/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 15, 4, 74, 12, 98, 25], ⟨237, true, (142317/1000000)⟩⟩, ⟨.polynomial 48, [9, 35], ⟨39, true, (709271/1000000)⟩⟩, ⟨.polynomial 49, [10, 76], ⟨89, true, (4403/6250)⟩⟩]
def state8 : List Endpoint := [⟨89, true, (4403/6250)⟩, ⟨39, true, (709271/1000000)⟩, ⟨237, true, (142317/1000000)⟩, ⟨37, true, (202093/1000000)⟩, ⟨27, true, (125187/1000000)⟩, ⟨357, true, (49211/500000)⟩, ⟨368, true, (100549/1000000)⟩, ⟨679, true, (8529/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [3, 38, 50], ⟨34, true, (230423/500000)⟩⟩, ⟨.polynomial 51, [4, 13, 6], ⟨35, true, (265467/500000)⟩⟩, ⟨.polynomial 52, [40, 42, 22], ⟨48, true, (51683/125000)⟩⟩, ⟨.polynomial 53, [48, 106, 25], ⟨49, true, (351371/1000000)⟩⟩, ⟨.polynomial 54, [16, 44, 23], ⟨58, true, (31291/62500)⟩⟩, ⟨.polynomial 55, [7, 103, 55], ⟨234, true, (350051/1000000)⟩⟩, ⟨.polynomial 0, [21, 103, 93], ⟨123, true, (342017/1000000)⟩⟩, ⟨.polynomial 56, [9, 51, 91], ⟨239, true, (96979/250000)⟩⟩]
def state9 : List Endpoint := [⟨239, true, (96979/250000)⟩, ⟨123, true, (342017/1000000)⟩, ⟨234, true, (350051/1000000)⟩, ⟨58, true, (31291/62500)⟩, ⟨49, true, (351371/1000000)⟩, ⟨48, true, (51683/125000)⟩, ⟨35, true, (265467/500000)⟩, ⟨34, true, (230423/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨239, true, (96979/250000)⟩, ⟨123, true, (342017/1000000)⟩, ⟨234, true, (350051/1000000)⟩, ⟨58, true, (31291/62500)⟩, ⟨49, true, (351371/1000000)⟩, ⟨48, true, (51683/125000)⟩, ⟨35, true, (265467/500000)⟩, ⟨34, true, (230423/500000)⟩, ⟨89, true, (4403/6250)⟩, ⟨39, true, (709271/1000000)⟩, ⟨237, true, (142317/1000000)⟩, ⟨37, true, (202093/1000000)⟩, ⟨27, true, (125187/1000000)⟩, ⟨357, true, (49211/500000)⟩, ⟨368, true, (100549/1000000)⟩, ⟨679, true, (8529/62500)⟩, ⟨179, true, (168147/1000000)⟩, ⟨567, true, (19307/125000)⟩, ⟨79, true, (175191/500000)⟩, ⟨67, true, (10463/100000)⟩, ⟨57, true, (230419/1000000)⟩, ⟨689, false, (613561/1000000)⟩, ⟨467, true, (132341/1000000)⟩, ⟨267, true, (12141/100000)⟩, ⟨789, true, (117723/1000000)⟩, ⟨578, true, (807/6250)⟩, ⟨478, true, (16041/125000)⟩, ⟨457, true, (28249/250000)⟩, ⟨456, true, (130659/1000000)⟩, ⟨59, true, (67853/200000)⟩, ⟨369, false, (565093/1000000)⟩, ⟨367, true, (97791/1000000)⟩, ⟨389, true, (14003/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 31, 40, 43, 45, 60, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 118, 120, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 57, [73, 23, 56], ⟨127, true, (30741/100000)⟩⟩, ⟨.polynomial 58, [14, 32, 18], ⟨356, true, (350669/1000000)⟩⟩, ⟨.polynomial 59, [65, 63, 18], ⟨139, true, (354147/1000000)⟩⟩, ⟨.polynomial 60, [25, 29, 57], ⟨468, true, (353669/1000000)⟩⟩, ⟨.polynomial 61, [21, 29, 58], ⟨568, true, (5884/15625)⟩⟩, ⟨.polynomial 62, [59, 20, 29], ⟨689, true, (347187/1000000)⟩⟩, ⟨.polynomial 63, [92, 10, 89, 13, 56], ⟨24, true, (194159/1000000)⟩⟩, ⟨.polynomial 1, [93, 36, 90, 13, 57], ⟨25, true, (54087/250000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (54087/250000)⟩, ⟨24, true, (194159/1000000)⟩, ⟨689, true, (347187/1000000)⟩, ⟨568, true, (5884/15625)⟩, ⟨468, true, (353669/1000000)⟩, ⟨139, true, (354147/1000000)⟩, ⟨356, true, (350669/1000000)⟩, ⟨127, true, (30741/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [94, 16, 91, 41, 58], ⟨28, true, (55769/500000)⟩⟩, ⟨.polynomial 3, [15, 87, 18, 90, 53], ⟨36, true, (87379/500000)⟩⟩, ⟨.polynomial 4, [91, 18, 13, 88, 54], ⟨68, true, (169817/1000000)⟩⟩, ⟨.polynomial 6, [97, 43, 20, 88, 51], ⟨38, true, (25359/250000)⟩⟩, ⟨.polynomial 64, [19, 73, 23, 79, 62], ⟨347, true, (60799/500000)⟩⟩, ⟨.polynomial 7, [1, 80, 22, 81, 66], ⟨389, true, (115219/1000000)⟩⟩, ⟨.polynomial 8, [15, 82, 91, 83, 56], ⟨138, true, (123451/1000000)⟩⟩, ⟨.polynomial 65, [18, 73, 44, 74, 64], ⟨589, true, (118109/1000000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (118109/1000000)⟩, ⟨138, true, (123451/1000000)⟩, ⟨389, true, (115219/1000000)⟩, ⟨347, true, (60799/500000)⟩, ⟨38, true, (25359/250000)⟩, ⟨68, true, (169817/1000000)⟩, ⟨36, true, (87379/500000)⟩, ⟨28, true, (55769/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [85, 73, 13, 76, 51], ⟨149, true, (10657/100000)⟩⟩, ⟨.polynomial 12, [22, 1, 25, 76, 62], ⟨489, true, (130463/1000000)⟩⟩, ⟨.polynomial 14, [27, 76, 47, 85, 65], ⟨359, true, (7917/40000)⟩⟩, ⟨.polynomial 16, [37, 5, 27, 80, 69], ⟨789, true, (63747/500000)⟩⟩, ⟨.polynomial 17, [49, 2, 28, 78, 67], ⟨589, true, (2657/20000)⟩⟩, ⟨.polynomial 67, [75, 50, 1, 102, 15, 41, 66], ⟨679, true, (35199/250000)⟩⟩, ⟨.polynomial 68, [88, 100, 86, 51, 20, 101, 72], ⟨156, true, (17071/125000)⟩⟩, ⟨.polynomial 69, [4, 16, 52, 25, 32, 99, 75], ⟨249, true, (159937/500000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (159937/500000)⟩, ⟨156, true, (17071/125000)⟩, ⟨679, true, (35199/250000)⟩, ⟨589, true, (2657/20000)⟩, ⟨789, true, (63747/500000)⟩, ⟨359, true, (7917/40000)⟩, ⟨489, true, (130463/1000000)⟩, ⟨149, true, (10657/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [87, 0, 85, 99, 21, 98, 66], ⟨179, true, (86137/500000)⟩⟩, ⟨.polynomial 70, [107, 98, 53, 110, 106, 100, 63], ⟨46, true, (12007/125000)⟩⟩, ⟨.polynomial 71, [93, 38, 30, 36, 35, 100, 79], ⟨279, true, (184053/1000000)⟩⟩, ⟨.polynomial 23, [97, 26, 87, 37, 93, 101, 63], ⟨257, true, (119571/1000000)⟩⟩, ⟨.polynomial 72, [19, 95, 36, 30, 111, 96, 81], ⟨289, true, (11529/31250)⟩⟩, ⟨.polynomial 25, [3, 26, 107, 98, 33, 93, 80], ⟨469, true, (22039/125000)⟩⟩, ⟨.polynomial 26, [111, 27, 108, 96, 59, 94, 81], ⟨569, true, (86173/500000)⟩⟩, ⟨.polynomial 73, [34, 92, 10, 42, 60, 93, 74], ⟨357, true, (479/4000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (479/4000)⟩, ⟨569, true, (86173/500000)⟩, ⟨469, true, (22039/125000)⟩, ⟨289, true, (11529/31250)⟩, ⟨257, true, (119571/1000000)⟩, ⟨279, true, (184053/1000000)⟩, ⟨46, true, (12007/125000)⟩, ⟨179, true, (86137/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [25, 93, 106, 41, 44, 99, 72], ⟨47, true, (159403/1000000)⟩⟩, ⟨.polynomial 28, [52, 19, 87, 42, 22, 94, 63], ⟨78, true, (166009/1000000)⟩⟩, ⟨.polynomial 29, [109, 95, 33, 101, 108, 31, 74], ⟨147, true, (57231/250000)⟩⟩, ⟨.polynomial 30, [57, 21, 89, 102, 31, 96, 65], ⟨478, true, (8283/62500)⟩⟩, ⟨.polynomial 75, [17, 3, 65, 23, 45, 63, 88], ⟨479, true, (349/2000)⟩⟩, ⟨.polynomial 76, [28, 6, 8, 118, 120, 32, 80], ⟨256, true, (90473/500000)⟩⟩, ⟨.polynomial 32, [26, 16, 24, 57, 47, 92, 81], ⟨367, true, (21061/200000)⟩⟩, ⟨.polynomial 77, [2, 53, 100, 35, 106, 93, 60], ⟨347, true, (125803/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (125803/1000000)⟩, ⟨367, true, (21061/200000)⟩, ⟨256, true, (90473/500000)⟩, ⟨479, true, (349/2000)⟩, ⟨478, true, (8283/62500)⟩, ⟨147, true, (57231/250000)⟩, ⟨78, true, (166009/1000000)⟩, ⟨47, true, (159403/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨347, true, (125803/1000000)⟩, ⟨367, true, (21061/200000)⟩, ⟨256, true, (90473/500000)⟩, ⟨478, true, (8283/62500)⟩, ⟨147, true, (57231/250000)⟩, ⟨78, true, (166009/1000000)⟩, ⟨47, true, (159403/1000000)⟩, ⟨357, true, (479/4000)⟩, ⟨569, true, (86173/500000)⟩, ⟨469, true, (22039/125000)⟩, ⟨257, true, (119571/1000000)⟩, ⟨279, true, (184053/1000000)⟩, ⟨46, true, (12007/125000)⟩, ⟨179, true, (86137/500000)⟩, ⟨156, true, (17071/125000)⟩, ⟨679, true, (35199/250000)⟩, ⟨589, true, (2657/20000)⟩, ⟨789, true, (63747/500000)⟩, ⟨149, true, (10657/100000)⟩, ⟨138, true, (123451/1000000)⟩, ⟨389, true, (115219/1000000)⟩, ⟨38, true, (25359/250000)⟩, ⟨36, true, (87379/500000)⟩, ⟨25, true, (54087/250000)⟩, ⟨568, true, (5884/15625)⟩, ⟨127, true, (30741/100000)⟩, ⟨239, true, (96979/250000)⟩, ⟨89, true, (4403/6250)⟩, ⟨39, true, (709271/1000000)⟩, ⟨237, true, (142317/1000000)⟩, ⟨37, true, (202093/1000000)⟩, ⟨27, true, (125187/1000000)⟩, ⟨79, true, (175191/500000)⟩, ⟨57, true, (230419/1000000)⟩, ⟨689, false, (613561/1000000)⟩, ⟨467, true, (132341/1000000)⟩, ⟨578, true, (807/6250)⟩, ⟨456, true, (130659/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 26, 28, 30, 32, 35, 39, 40, 48, 49, 50, 51, 52, 58, 60, 61, 62, 65, 68, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [86, 17, 26, 5, 84, 63, 52], ⟨278, true, (123057/1000000)⟩⟩, ⟨.polynomial 79, [31, 34, 8], ⟨35, true, (276131/500000)⟩⟩, ⟨.polynomial 34, [24, 54, 81], ⟨369, false, (140691/250000)⟩⟩, ⟨.polynomial 35, [15, 82, 12], ⟨49, true, (45671/125000)⟩⟩, ⟨.polynomial 36, [10, 9, 7], ⟨48, true, (22897/50000)⟩⟩, ⟨.polynomial 37, [87, 84, 13], ⟨59, true, (179173/500000)⟩⟩, ⟨.polynomial 38, [39, 11, 42], ⟨58, true, (131387/250000)⟩⟩, ⟨.polynomial 41, [36, 17, 14], ⟨235, true, (190819/500000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (190819/500000)⟩, ⟨58, true, (131387/250000)⟩, ⟨59, true, (179173/500000)⟩, ⟨48, true, (22897/50000)⟩, ⟨49, true, (45671/125000)⟩, ⟨369, false, (140691/250000)⟩, ⟨35, true, (276131/500000)⟩, ⟨278, true, (123057/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [37, 19, 70], ⟨239, true, (41937/100000)⟩⟩, ⟨.polynomial 44, [73, 71, 22], ⟨139, true, (179137/500000)⟩⟩, ⟨.polynomial 45, [11, 72, 25], ⟨369, true, (339101/1000000)⟩⟩, ⟨.polynomial 46, [46, 14, 66], ⟨468, true, (357869/1000000)⟩⟩, ⟨.polynomial 80, [67, 27, 29], ⟨689, true, (36129/100000)⟩⟩, ⟨.polynomial 47, [1, 47], ⟨489, true, (143231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [66, 3, 93, 36, 35, 60], ⟨68, false, (409117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [67, 4, 94, 37, 11, 83], ⟨469, true, (181389/1000000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (181389/1000000)⟩, ⟨68, false, (409117/1000000)⟩, ⟨489, true, (143231/1000000)⟩, ⟨689, true, (36129/100000)⟩, ⟨468, true, (357869/1000000)⟩, ⟨369, true, (339101/1000000)⟩, ⟨139, true, (179137/500000)⟩, ⟨239, true, (41937/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 78, 48, 46, 99, 87, 75], ⟨457, true, (11497/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [69, 79, 49, 47, 12, 86, 3], ⟨478, true, (18261/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [70, 80, 50, 48, 11, 84, 34], ⟨578, true, (37783/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [68, 33, 100, 101, 50, 29, 44], ⟨267, true, (147201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 34, 101, 102, 26, 3, 24], ⟨467, true, (140221/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [68, 29, 100, 103, 19, 49], ⟨36, true, (44441/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [69, 30, 101, 104, 15, 49], ⟨68, true, (43331/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [70, 31, 102, 105, 109, 15, 14], ⟨236, true, (179661/1000000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (179661/1000000)⟩, ⟨68, true, (43331/250000)⟩, ⟨36, true, (44441/250000)⟩, ⟨467, true, (140221/1000000)⟩, ⟨267, true, (147201/1000000)⟩, ⟨578, true, (37783/250000)⟩, ⟨478, true, (18261/125000)⟩, ⟨457, true, (11497/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 8,9, true⟩, [70, 11, 103, 1, 70], ⟨689, false, (610171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [71, 42, 57, 30, 111, 103, 16], ⟨237, true, (77407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 26, 101, 0, 49, 24, 109], ⟨57, true, (117777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [72, 27, 102, 1, 100, 17, 45], ⟨179, true, (34981/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [73, 28, 103, 2, 100, 17, 12], ⟨679, true, (148411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 36, 39, 3, 114, 7, 111], ⟨67, true, (5323/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [74, 37, 40, 4, 114, 58, 24], ⟨79, true, (181819/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [73, 13, 30, 106, 33, 68, 55], ⟨567, true, (88221/500000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (88221/500000)⟩, ⟨79, true, (181819/500000)⟩, ⟨67, true, (5323/50000)⟩, ⟨679, true, (148411/1000000)⟩, ⟨179, true, (34981/200000)⟩, ⟨57, true, (117777/500000)⟩, ⟨237, true, (77407/500000)⟩, ⟨689, false, (610171/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (88221/500000)⟩, ⟨79, true, (181819/500000)⟩, ⟨67, true, (5323/50000)⟩, ⟨679, true, (148411/1000000)⟩, ⟨179, true, (34981/200000)⟩, ⟨57, true, (117777/500000)⟩, ⟨689, false, (610171/1000000)⟩, ⟨236, true, (179661/1000000)⟩, ⟨36, true, (44441/250000)⟩, ⟨467, true, (140221/1000000)⟩, ⟨267, true, (147201/1000000)⟩, ⟨578, true, (37783/250000)⟩, ⟨457, true, (11497/100000)⟩, ⟨469, true, (181389/1000000)⟩, ⟨68, false, (409117/1000000)⟩, ⟨489, true, (143231/1000000)⟩, ⟨468, true, (357869/1000000)⟩, ⟨239, true, (41937/100000)⟩, ⟨59, true, (179173/500000)⟩, ⟨48, true, (22897/50000)⟩, ⟨369, false, (140691/250000)⟩, ⟨347, true, (125803/1000000)⟩, ⟨367, true, (21061/200000)⟩, ⟨78, true, (166009/1000000)⟩, ⟨47, true, (159403/1000000)⟩, ⟨357, true, (479/4000)⟩, ⟨279, true, (184053/1000000)⟩, ⟨46, true, (12007/125000)⟩, ⟨789, true, (63747/500000)⟩, ⟨138, true, (123451/1000000)⟩, ⟨389, true, (115219/1000000)⟩, ⟨38, true, (25359/250000)⟩, ⟨39, true, (709271/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 26, 27, 29, 32, 33, 37, 38, 39, 43, 44, 49, 51, 52, 53, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [36, 51, 67, 69, 73, 29, 30], ⟨368, true, (20559/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [21, 4, 58, 23, 82, 81, 80], ⟨27, true, (31951/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [22, 5, 59, 24, 66, 18, 17], ⟨478, true, (14617/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 31, 6, 53, 11, 34, 35], ⟨37, true, (52507/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 32, 7, 54, 11, 77, 21], ⟨237, true, (160851/1000000)⟩⟩, ⟨.polynomial 81, [24, 46], ⟨489, true, (146911/1000000)⟩⟩, ⟨.polynomial 48, [8, 28], ⟨39, true, (143723/200000)⟩⟩, ⟨.polynomial 49, [9, 57], ⟨89, true, (70631/100000)⟩⟩]
def state19 : List Endpoint := [⟨89, true, (70631/100000)⟩, ⟨39, true, (143723/200000)⟩, ⟨489, true, (146911/1000000)⟩, ⟨237, true, (160851/1000000)⟩, ⟨37, true, (52507/250000)⟩, ⟨478, true, (14617/100000)⟩, ⟨27, true, (31951/250000)⟩, ⟨368, true, (20559/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [4, 32, 29], ⟨34, true, (247617/500000)⟩⟩, ⟨.polynomial 51, [5, 14, 34], ⟨35, true, (141333/250000)⟩⟩, ⟨.polynomial 82, [57, 18, 84], ⟨369, false, (279879/500000)⟩⟩, ⟨.polynomial 83, [58, 12, 68], ⟨37, false, (93471/250000)⟩⟩, ⟨.polynomial 83, [59, 8, 69], ⟨79, false, (263747/500000)⟩⟩, ⟨.polynomial 53, [40, 87, 26], ⟨49, true, (74089/200000)⟩⟩, ⟨.polynomial 54, [19, 37, 25], ⟨58, true, (110539/200000)⟩⟩, ⟨.polynomial 55, [10, 85, 36], ⟨234, true, (189827/500000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (189827/500000)⟩, ⟨58, true, (110539/200000)⟩, ⟨49, true, (74089/200000)⟩, ⟨79, false, (263747/500000)⟩, ⟨37, false, (93471/250000)⟩, ⟨369, false, (279879/500000)⟩, ⟨35, true, (141333/250000)⟩, ⟨34, true, (247617/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 0, [23, 85, 76], ⟨123, true, (365661/1000000)⟩⟩, ⟨.polynomial 56, [12, 43, 74], ⟨239, true, (27369/62500)⟩⟩, ⟨.polynomial 57, [87, 28, 70], ⟨127, true, (333201/1000000)⟩⟩, ⟨.polynomial 58, [44, 41, 19], ⟨356, true, (401497/1000000)⟩⟩, ⟨.polynomial 59, [79, 77, 24], ⟨139, true, (72181/200000)⟩⟩, ⟨.polynomial 84, [43, 78, 24], ⟨369, true, (86679/250000)⟩⟩, ⟨.polynomial 60, [31, 19, 72], ⟨468, true, (379391/1000000)⟩⟩, ⟨.polynomial 61, [23, 34, 73], ⟨568, true, (210287/500000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (210287/500000)⟩, ⟨468, true, (379391/1000000)⟩, ⟨369, true, (86679/250000)⟩, ⟨139, true, (72181/200000)⟩, ⟨356, true, (401497/1000000)⟩, ⟨127, true, (333201/1000000)⟩, ⟨239, true, (27369/62500)⟩, ⟨123, true, (365661/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [74, 27, 52], ⟨689, true, (73781/200000)⟩⟩, ⟨.polynomial 63, [106, 11, 104, 16, 72], ⟨24, true, (207847/1000000)⟩⟩, ⟨.polynomial 1, [107, 44, 105, 16, 73], ⟨25, true, (5751/25000)⟩⟩, ⟨.polynomial 2, [108, 19, 106, 58, 74], ⟨28, true, (56583/500000)⟩⟩, ⟨.polynomial 85, [24, 102, 21, 30, 15], ⟨36, true, (182061/1000000)⟩⟩, ⟨.polynomial 4, [106, 21, 14, 103, 71], ⟨68, true, (2772/15625)⟩⟩, ⟨.polynomial 6, [111, 60, 23, 103, 68], ⟨38, true, (20597/200000)⟩⟩, ⟨.polynomial 64, [22, 88, 27, 94, 78], ⟨347, true, (128197/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (128197/1000000)⟩, ⟨38, true, (20597/200000)⟩, ⟨68, true, (2772/15625)⟩, ⟨36, true, (182061/1000000)⟩, ⟨28, true, (56583/500000)⟩, ⟨25, true, (5751/25000)⟩, ⟨24, true, (207847/1000000)⟩, ⟨689, true, (73781/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [1, 95, 25, 96, 81], ⟨389, true, (116811/1000000)⟩⟩, ⟨.polynomial 8, [16, 97, 106, 98, 73], ⟨138, true, (63391/500000)⟩⟩, ⟨.polynomial 66, [99, 87, 13, 90, 68], ⟨149, true, (53761/500000)⟩⟩, ⟨.polynomial 86, [112, 10, 109, 11, 49], ⟨569, true, (179463/1000000)⟩⟩, ⟨.polynomial 87, [59, 93, 37, 94, 24], ⟨789, true, (4117/31250)⟩⟩, ⟨.polynomial 14, [30, 91, 55, 100, 82], ⟨359, true, (102809/500000)⟩⟩, ⟨.polynomial 88, [24, 16, 112, 101, 85], ⟨469, true, (186859/1000000)⟩⟩, ⟨.polynomial 17, [57, 33, 31, 93, 84], ⟨589, true, (143201/1000000)⟩⟩]
def state23 : List Endpoint := [⟨589, true, (143201/1000000)⟩, ⟨469, true, (186859/1000000)⟩, ⟨359, true, (102809/500000)⟩, ⟨789, true, (4117/31250)⟩, ⟨569, true, (179463/1000000)⟩, ⟨149, true, (53761/500000)⟩, ⟨138, true, (63391/500000)⟩, ⟨389, true, (116811/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨589, true, (143201/1000000)⟩, ⟨469, true, (186859/1000000)⟩, ⟨359, true, (102809/500000)⟩, ⟨789, true, (4117/31250)⟩, ⟨569, true, (179463/1000000)⟩, ⟨149, true, (53761/500000)⟩, ⟨138, true, (63391/500000)⟩, ⟨389, true, (116811/1000000)⟩, ⟨347, true, (128197/1000000)⟩, ⟨38, true, (20597/200000)⟩, ⟨68, true, (2772/15625)⟩, ⟨36, true, (182061/1000000)⟩, ⟨28, true, (56583/500000)⟩, ⟨25, true, (5751/25000)⟩, ⟨24, true, (207847/1000000)⟩, ⟨689, true, (73781/200000)⟩, ⟨568, true, (210287/500000)⟩, ⟨468, true, (379391/1000000)⟩, ⟨139, true, (72181/200000)⟩, ⟨356, true, (401497/1000000)⟩, ⟨127, true, (333201/1000000)⟩, ⟨239, true, (27369/62500)⟩, ⟨234, true, (189827/500000)⟩, ⟨58, true, (110539/200000)⟩, ⟨49, true, (74089/200000)⟩, ⟨79, false, (263747/500000)⟩, ⟨369, false, (279879/500000)⟩, ⟨39, true, (143723/200000)⟩, ⟨237, true, (160851/1000000)⟩, ⟨37, true, (52507/250000)⟩, ⟨478, true, (14617/100000)⟩, ⟨27, true, (31951/250000)⟩, ⟨368, true, (20559/200000)⟩, ⟨79, true, (181819/500000)⟩, ⟨67, true, (5323/50000)⟩, ⟨57, true, (117777/500000)⟩, ⟨689, false, (610171/1000000)⟩, ⟨578, true, (37783/250000)⟩, ⟨457, true, (11497/100000)⟩, ⟨59, true, (179173/500000)⟩, ⟨46, true, (12007/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 33, 35, 36, 37, 38, 39, 41, 42, 45, 46, 51, 52, 58, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [58, 39, 3, 85, 15, 35, 51], ⟨679, true, (75571/500000)⟩⟩, ⟨.polynomial 68, [71, 83, 69, 40, 20, 84, 56], ⟨156, true, (36099/250000)⟩⟩, ⟨.polynomial 69, [4, 16, 41, 24, 29, 82, 58], ⟨249, true, (86591/250000)⟩⟩, ⟨.polynomial 21, [70, 0, 68, 82, 21, 81, 51], ⟨179, true, (176959/1000000)⟩⟩, ⟨.polynomial 71, [75, 35, 28, 32, 31, 82, 61], ⟨279, true, (197619/1000000)⟩⟩, ⟨.polynomial 23, [79, 25, 69, 33, 75, 83, 48], ⟨257, true, (15727/125000)⟩⟩, ⟨.polynomial 73, [29, 71, 6, 35, 45, 72, 55], ⟨357, true, (130979/1000000)⟩⟩, ⟨.polynomial 74, [21, 72, 85, 34, 38, 78, 53], ⟨47, true, (163247/1000000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (163247/1000000)⟩, ⟨357, true, (130979/1000000)⟩, ⟨257, true, (15727/125000)⟩, ⟨279, true, (197619/1000000)⟩, ⟨179, true, (176959/1000000)⟩, ⟨249, true, (86591/250000)⟩, ⟨156, true, (36099/250000)⟩, ⟨679, true, (75571/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [42, 15, 66, 35, 18, 73, 34], ⟨78, true, (42771/250000)⟩⟩, ⟨.polynomial 29, [88, 74, 29, 80, 87, 27, 55], ⟨147, true, (239611/1000000)⟩⟩, ⟨.polynomial 75, [12, 2, 49, 18, 37, 48, 66], ⟨479, true, (184969/1000000)⟩⟩, ⟨.polynomial 89, [100, 15, 32, 96, 98, 30, 66], ⟨256, true, (204007/1000000)⟩⟩, ⟨.polynomial 32, [21, 11, 19, 46, 39, 70, 61], ⟨367, true, (54097/500000)⟩⟩, ⟨.polynomial 77, [2, 45, 78, 30, 84, 71, 49], ⟨347, true, (132829/1000000)⟩⟩, ⟨.polynomial 78, [103, 17, 35, 5, 101, 80, 69], ⟨278, true, (681/5000)⟩⟩, ⟨.polynomial 79, [44, 50, 8], ⟨35, true, (576561/1000000)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (576561/1000000)⟩, ⟨278, true, (681/5000)⟩, ⟨347, true, (132829/1000000)⟩, ⟨367, true, (54097/500000)⟩, ⟨256, true, (204007/1000000)⟩, ⟨479, true, (184969/1000000)⟩, ⟨147, true, (239611/1000000)⟩, ⟨78, true, (42771/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [27, 71, 98], ⟨369, false, (555461/1000000)⟩⟩, ⟨.polynomial 35, [57, 99, 18], ⟨49, true, (75183/200000)⟩⟩, ⟨.polynomial 36, [10, 9, 48], ⟨48, true, (480501/1000000)⟩⟩, ⟨.polynomial 37, [104, 101, 23], ⟨59, true, (365463/1000000)⟩⟩, ⟨.polynomial 38, [55, 11, 57], ⟨58, true, (55777/100000)⟩⟩, ⟨.polynomial 40, [31, 103, 70], ⟨689, false, (606087/1000000)⟩⟩, ⟨.polynomial 90, [13, 55, 71], ⟨789, false, (341773/1000000)⟩⟩, ⟨.polynomial 91, [51, 101, 9], ⟨234, true, (9667/25000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (9667/25000)⟩, ⟨789, false, (341773/1000000)⟩, ⟨689, false, (606087/1000000)⟩, ⟨58, true, (55777/100000)⟩, ⟨59, true, (365463/1000000)⟩, ⟨48, true, (480501/1000000)⟩, ⟨49, true, (75183/200000)⟩, ⟨369, false, (555461/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [52, 18, 17], ⟨235, true, (208823/500000)⟩⟩, ⟨.polynomial 42, [53, 20, 90], ⟨239, true, (45147/100000)⟩⟩, ⟨.polynomial 92, [20, 11, 63], ⟨258, true, (103287/250000)⟩⟩, ⟨.polynomial 93, [12, 22, 30], ⟨289, true, (465563/1000000)⟩⟩, ⟨.polynomial 44, [95, 93, 24], ⟨139, true, (362959/1000000)⟩⟩, ⟨.polynomial 45, [16, 94, 28], ⟨369, true, (22021/62500)⟩⟩, ⟨.polynomial 47, [47, 8], ⟨489, true, (19327/125000)⟩⟩, ⟨.polynomial 94, [7], ⟨123, true, (9667/25000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (9667/25000)⟩, ⟨489, true, (19327/125000)⟩, ⟨369, true, (22021/62500)⟩, ⟨139, true, (362959/1000000)⟩, ⟨289, true, (465563/1000000)⟩, ⟨258, true, (103287/250000)⟩, ⟨239, true, (45147/100000)⟩, ⟨235, true, (208823/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [87, 2, 114, 43, 41, 81], ⟨68, false, (15799/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [88, 3, 115, 44, 119, 107, 95], ⟨456, true, (65447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [89, 4, 116, 45, 16, 105], ⟨469, true, (95843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [90, 100, 68, 64, 91, 15], ⟨57, false, (29017/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [91, 101, 69, 65, 122, 110, 98], ⟨457, true, (115457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [92, 102, 70, 66, 18, 109, 6], ⟨478, true, (151973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [93, 103, 71, 67, 17, 107, 38], ⟨578, true, (157739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [91, 37, 123, 124, 70, 33, 59], ⟨267, true, (155473/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (155473/1000000)⟩, ⟨578, true, (157739/1000000)⟩, ⟨478, true, (151973/1000000)⟩, ⟨457, true, (115457/1000000)⟩, ⟨57, false, (29017/62500)⟩, ⟨469, true, (95843/500000)⟩, ⟨456, true, (65447/500000)⟩, ⟨68, false, (15799/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨267, true, (155473/1000000)⟩, ⟨578, true, (157739/1000000)⟩, ⟨478, true, (151973/1000000)⟩, ⟨457, true, (115457/1000000)⟩, ⟨57, false, (29017/62500)⟩, ⟨469, true, (95843/500000)⟩, ⟨456, true, (65447/500000)⟩, ⟨68, false, (15799/40000)⟩, ⟨123, true, (9667/25000)⟩, ⟨489, true, (19327/125000)⟩, ⟨369, true, (22021/62500)⟩, ⟨139, true, (362959/1000000)⟩, ⟨289, true, (465563/1000000)⟩, ⟨258, true, (103287/250000)⟩, ⟨239, true, (45147/100000)⟩, ⟨235, true, (208823/500000)⟩, ⟨789, false, (341773/1000000)⟩, ⟨59, true, (365463/1000000)⟩, ⟨369, false, (555461/1000000)⟩, ⟨35, true, (576561/1000000)⟩, ⟨278, true, (681/5000)⟩, ⟨347, true, (132829/1000000)⟩, ⟨367, true, (54097/500000)⟩, ⟨256, true, (204007/1000000)⟩, ⟨147, true, (239611/1000000)⟩, ⟨78, true, (42771/250000)⟩, ⟨47, true, (163247/1000000)⟩, ⟨357, true, (130979/1000000)⟩, ⟨257, true, (15727/125000)⟩, ⟨279, true, (197619/1000000)⟩, ⟨156, true, (36099/250000)⟩, ⟨679, true, (75571/500000)⟩, ⟨589, true, (143201/1000000)⟩, ⟨789, true, (4117/31250)⟩, ⟨569, true, (179463/1000000)⟩, ⟨149, true, (53761/500000)⟩, ⟨138, true, (63391/500000)⟩, ⟨389, true, (116811/1000000)⟩, ⟨38, true, (20597/200000)⟩, ⟨28, true, (56583/500000)⟩, ⟨25, true, (5751/25000)⟩, ⟨568, true, (210287/500000)⟩, ⟨468, true, (379391/1000000)⟩, ⟨79, false, (263747/500000)⟩, ⟨39, true, (143723/200000)⟩, ⟨79, true, (181819/500000)⟩, ⟨67, true, (5323/50000)⟩, ⟨46, true, (12007/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 40, 43, 44, 45, 46, 47, 49, 52, 53, 56, 57, 65, 67, 73, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [59, 30, 91, 92, 26, 3, 24], ⟨467, true, (143407/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [58, 35, 90, 93, 20, 45], ⟨36, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [59, 36, 91, 94, 98, 17, 16], ⟨236, true, (94629/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [60, 37, 92, 95, 42, 16, 15], ⟨268, true, (205093/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [47, 35, 93, 50, 60, 20], ⟨689, false, (151331/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [61, 38, 50, 30, 101, 93, 19], ⟨237, true, (16297/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 27, 91, 0, 46, 25, 99], ⟨57, true, (121091/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [62, 28, 92, 1, 90, 18, 42], ⟨179, true, (178027/1000000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (178027/1000000)⟩, ⟨57, true, (121091/500000)⟩, ⟨237, true, (16297/100000)⟩, ⟨689, false, (151331/250000)⟩, ⟨268, true, (205093/1000000)⟩, ⟨236, true, (94629/500000)⟩, ⟨36, true, (22813/125000)⟩, ⟨467, true, (143407/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 35, 36, 2, 103, 6, 100], ⟨67, true, (21591/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [63, 36, 37, 3, 103, 53, 26], ⟨79, true, (11599/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [64, 37, 38, 4, 92, 20, 44], ⟨679, true, (31009/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [63, 13, 31, 96, 34, 17, 52], ⟨567, true, (47137/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [63, 78, 94, 96, 100, 48, 49], ⟨368, true, (10371/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [31, 2, 85, 35, 109, 108, 107], ⟨27, true, (129229/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [32, 3, 86, 36, 93, 56, 23], ⟨478, true, (152951/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 48, 4, 80, 13, 53, 59], ⟨37, true, (1719/8000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (1719/8000)⟩, ⟨478, true, (152951/1000000)⟩, ⟨27, true, (129229/1000000)⟩, ⟨368, true, (10371/100000)⟩, ⟨567, true, (47137/250000)⟩, ⟨679, true, (31009/200000)⟩, ⟨79, true, (11599/31250)⟩, ⟨67, true, (21591/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 49, 5, 81, 13, 104, 30], ⟨237, true, (169023/1000000)⟩⟩, ⟨.polynomial 48, [8, 39], ⟨39, true, (722999/1000000)⟩⟩, ⟨.polynomial 49, [9, 83], ⟨89, true, (141561/200000)⟩⟩, ⟨.polynomial 50, [3, 45, 40], ⟨34, true, (510951/1000000)⟩⟩, ⟨.polynomial 51, [4, 13, 47], ⟨35, true, (147009/250000)⟩⟩, ⟨.polynomial 82, [83, 19, 110], ⟨369, false, (277509/500000)⟩⟩, ⟨.polynomial 83, [84, 12, 94], ⟨37, false, (183177/500000)⟩⟩, ⟨.polynomial 83, [85, 7, 95], ⟨79, false, (522647/1000000)⟩⟩]
def state31 : List Endpoint := [⟨79, false, (522647/1000000)⟩, ⟨37, false, (183177/500000)⟩, ⟨369, false, (277509/500000)⟩, ⟨35, true, (147009/250000)⟩, ⟨34, true, (510951/1000000)⟩, ⟨89, true, (141561/200000)⟩, ⟨39, true, (722999/1000000)⟩, ⟨237, true, (169023/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨79, false, (522647/1000000)⟩, ⟨37, false, (183177/500000)⟩, ⟨369, false, (277509/500000)⟩, ⟨35, true, (147009/250000)⟩, ⟨34, true, (510951/1000000)⟩, ⟨89, true, (141561/200000)⟩, ⟨39, true, (722999/1000000)⟩, ⟨237, true, (169023/1000000)⟩, ⟨37, true, (1719/8000)⟩, ⟨478, true, (152951/1000000)⟩, ⟨27, true, (129229/1000000)⟩, ⟨368, true, (10371/100000)⟩, ⟨567, true, (47137/250000)⟩, ⟨679, true, (31009/200000)⟩, ⟨79, true, (11599/31250)⟩, ⟨67, true, (21591/200000)⟩, ⟨179, true, (178027/1000000)⟩, ⟨57, true, (121091/500000)⟩, ⟨689, false, (151331/250000)⟩, ⟨268, true, (205093/1000000)⟩, ⟨467, true, (143407/1000000)⟩, ⟨267, true, (155473/1000000)⟩, ⟨578, true, (157739/1000000)⟩, ⟨457, true, (115457/1000000)⟩, ⟨57, false, (29017/62500)⟩, ⟨469, true, (95843/500000)⟩, ⟨68, false, (15799/40000)⟩, ⟨123, true, (9667/25000)⟩, ⟨59, true, (365463/1000000)⟩, ⟨347, true, (132829/1000000)⟩, ⟨367, true, (54097/500000)⟩, ⟨78, true, (42771/250000)⟩, ⟨47, true, (163247/1000000)⟩, ⟨357, true, (130979/1000000)⟩, ⟨279, true, (197619/1000000)⟩, ⟨589, true, (143201/1000000)⟩, ⟨789, true, (4117/31250)⟩, ⟨389, true, (116811/1000000)⟩, ⟨38, true, (20597/200000)⟩, ⟨46, true, (12007/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 27, 28, 29, 31, 32, 41, 45, 46, 49, 50, 51, 53, 56, 57, 61, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [32, 31, 9], ⟨48, true, (243641/500000)⟩⟩, ⟨.polynomial 53, [40, 82, 26], ⟨49, true, (190371/500000)⟩⟩, ⟨.polynomial 54, [19, 33, 24], ⟨58, true, (114201/200000)⟩⟩, ⟨.polynomial 55, [10, 80, 32], ⟨234, true, (98713/250000)⟩⟩, ⟨.polynomial 56, [11, 38, 68], ⟨239, true, (229821/500000)⟩⟩, ⟨.polynomial 57, [81, 26, 64], ⟨127, true, (341473/1000000)⟩⟩, ⟨.polynomial 58, [39, 36, 18], ⟨356, true, (427721/1000000)⟩⟩, ⟨.polynomial 59, [73, 71, 23], ⟨139, true, (364027/1000000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (364027/1000000)⟩, ⟨356, true, (427721/1000000)⟩, ⟨127, true, (341473/1000000)⟩, ⟨239, true, (229821/500000)⟩, ⟨234, true, (98713/250000)⟩, ⟨58, true, (114201/200000)⟩, ⟨49, true, (190371/500000)⟩, ⟨48, true, (243641/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 84, [38, 72, 21], ⟨369, true, (356239/1000000)⟩⟩, ⟨.polynomial 60, [29, 18, 66], ⟨468, true, (194679/500000)⟩⟩, ⟨.polynomial 61, [22, 32, 67], ⟨568, true, (439287/1000000)⟩⟩, ⟨.polynomial 62, [68, 24, 47], ⟨689, true, (379789/1000000)⟩⟩, ⟨.polynomial 63, [100, 10, 98, 16, 66], ⟨24, true, (5357/25000)⟩⟩, ⟨.polynomial 1, [101, 41, 99, 16, 67], ⟨25, true, (3726/15625)⟩⟩, ⟨.polynomial 2, [102, 19, 100, 52, 68], ⟨28, true, (56927/500000)⟩⟩, ⟨.polynomial 85, [23, 96, 21, 30, 15], ⟨36, true, (187573/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (187573/1000000)⟩, ⟨28, true, (56927/500000)⟩, ⟨25, true, (3726/15625)⟩, ⟨24, true, (5357/25000)⟩, ⟨689, true, (379789/1000000)⟩, ⟨568, true, (439287/1000000)⟩, ⟨468, true, (194679/500000)⟩, ⟨369, true, (356239/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [100, 21, 13, 97, 65], ⟨68, true, (90099/500000)⟩⟩, ⟨.polynomial 6, [105, 54, 23, 97, 62], ⟨38, true, (103723/1000000)⟩⟩, ⟨.polynomial 7, [0, 88, 24, 89, 74], ⟨389, true, (58781/500000)⟩⟩, ⟨.polynomial 8, [46, 90, 99, 91, 66], ⟨138, true, (8109/62500)⟩⟩, ⟨.polynomial 66, [92, 80, 12, 83, 61], ⟨149, true, (53981/500000)⟩⟩, ⟨.polynomial 86, [105, 9, 102, 10, 47], ⟨569, true, (192857/1000000)⟩⟩, ⟨.polynomial 87, [53, 86, 36, 87, 23], ⟨789, true, (34413/250000)⟩⟩, ⟨.polynomial 12, [22, 58, 28, 85, 73], ⟨489, true, (154713/1000000)⟩⟩]
def state34 : List Endpoint := [⟨489, true, (154713/1000000)⟩, ⟨789, true, (34413/250000)⟩, ⟨569, true, (192857/1000000)⟩, ⟨149, true, (53981/500000)⟩, ⟨138, true, (8109/62500)⟩, ⟨389, true, (58781/500000)⟩, ⟨38, true, (103723/1000000)⟩, ⟨68, true, (90099/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [30, 85, 52, 94, 76], ⟨359, true, (208589/1000000)⟩⟩, ⟨.polynomial 17, [53, 1, 30, 86, 77], ⟨589, true, (29617/200000)⟩⟩, ⟨.polynomial 67, [83, 54, 3, 110, 14, 43, 76], ⟨679, true, (158321/1000000)⟩⟩, ⟨.polynomial 95, [100, 110, 90, 11, 99, 111, 68], ⟨46, true, (96203/1000000)⟩⟩, ⟨.polynomial 96, [90, 42, 2, 60, 89, 59, 52], ⟨489, true, (16069/100000)⟩⟩, ⟨.polynomial 97, [108, 60, 52, 14, 106, 26, 82], ⟨257, true, (1593/12500)⟩⟩, ⟨.polynomial 68, [99, 111, 97, 58, 23, 112, 84], ⟨156, true, (14813/100000)⟩⟩, ⟨.polynomial 69, [6, 18, 59, 27, 37, 110, 86], ⟨249, true, (44861/125000)⟩⟩]
def state35 : List Endpoint := [⟨249, true, (44861/125000)⟩, ⟨156, true, (14813/100000)⟩, ⟨257, true, (1593/12500)⟩, ⟨489, true, (16069/100000)⟩, ⟨46, true, (96203/1000000)⟩, ⟨679, true, (158321/1000000)⟩, ⟨589, true, (29617/200000)⟩, ⟨359, true, (208589/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [98, 0, 96, 110, 24, 109, 79], ⟨179, true, (44791/250000)⟩⟩, ⟨.polynomial 98, [8, 43, 61, 40, 39, 3, 88], ⟨279, true, (12897/62500)⟩⟩, ⟨.polynomial 23, [107, 28, 97, 41, 103, 111, 76], ⟨257, true, (64067/500000)⟩⟩, ⟨.polynomial 73, [32, 99, 9, 43, 63, 100, 83], ⟨357, true, (67833/500000)⟩⟩, ⟨.polynomial 74, [23, 100, 113, 42, 46, 106, 81], ⟨47, true, (20641/125000)⟩⟩, ⟨.polynomial 28, [52, 18, 94, 43, 20, 101, 39], ⟨78, true, (2722/15625)⟩⟩, ⟨.polynomial 29, [116, 102, 32, 108, 115, 30, 83], ⟨147, true, (243157/1000000)⟩⟩, ⟨.polynomial 99, [60, 20, 96, 34, 58, 103, 41], ⟨278, true, (36079/250000)⟩⟩]
def state36 : List Endpoint := [⟨278, true, (36079/250000)⟩, ⟨147, true, (243157/1000000)⟩, ⟨78, true, (2722/15625)⟩, ⟨47, true, (20641/125000)⟩, ⟨357, true, (67833/500000)⟩, ⟨257, true, (64067/500000)⟩, ⟨279, true, (12897/62500)⟩, ⟨179, true, (44791/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨278, true, (36079/250000)⟩, ⟨147, true, (243157/1000000)⟩, ⟨78, true, (2722/15625)⟩, ⟨47, true, (20641/125000)⟩, ⟨357, true, (67833/500000)⟩, ⟨257, true, (64067/500000)⟩, ⟨279, true, (12897/62500)⟩, ⟨179, true, (44791/250000)⟩, ⟨156, true, (14813/100000)⟩, ⟨489, true, (16069/100000)⟩, ⟨46, true, (96203/1000000)⟩, ⟨679, true, (158321/1000000)⟩, ⟨589, true, (29617/200000)⟩, ⟨359, true, (208589/1000000)⟩, ⟨789, true, (34413/250000)⟩, ⟨569, true, (192857/1000000)⟩, ⟨149, true, (53981/500000)⟩, ⟨138, true, (8109/62500)⟩, ⟨389, true, (58781/500000)⟩, ⟨38, true, (103723/1000000)⟩, ⟨36, true, (187573/1000000)⟩, ⟨25, true, (3726/15625)⟩, ⟨568, true, (439287/1000000)⟩, ⟨468, true, (194679/500000)⟩, ⟨369, true, (356239/1000000)⟩, ⟨356, true, (427721/1000000)⟩, ⟨127, true, (341473/1000000)⟩, ⟨239, true, (229821/500000)⟩, ⟨79, false, (522647/1000000)⟩, ⟨37, false, (183177/500000)⟩, ⟨34, true, (510951/1000000)⟩, ⟨39, true, (722999/1000000)⟩, ⟨237, true, (169023/1000000)⟩, ⟨37, true, (1719/8000)⟩, ⟨478, true, (152951/1000000)⟩, ⟨27, true, (129229/1000000)⟩, ⟨368, true, (10371/100000)⟩, ⟨79, true, (11599/31250)⟩, ⟨67, true, (21591/200000)⟩, ⟨57, true, (121091/500000)⟩, ⟨689, false, (151331/250000)⟩, ⟨457, true, (115457/1000000)⟩, ⟨59, true, (365463/1000000)⟩, ⟨347, true, (132829/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 31, 33, 34, 35, 40, 41, 44, 46, 47, 48, 49, 50, 51, 54, 55, 57, 58, 63, 68, 69, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [13, 3, 42, 43, 31, 41, 58], ⟨479, true, (189919/1000000)⟩⟩, ⟨.polynomial 89, [92, 16, 28, 88, 90, 26, 58], ⟨256, true, (216751/1000000)⟩⟩, ⟨.polynomial 32, [21, 13, 20, 40, 33, 62, 53], ⟨367, true, (13741/125000)⟩⟩, ⟨.polynomial 77, [2, 39, 70, 26, 76, 63, 43], ⟨347, true, (136551/1000000)⟩⟩, ⟨.polynomial 100, [34, 19, 80, 88, 92, 28, 62], ⟨469, true, (4909/25000)⟩⟩, ⟨.polynomial 79, [38, 44, 9], ⟨35, true, (592723/1000000)⟩⟩, ⟨.polynomial 34, [26, 63, 90], ⟨369, false, (549949/1000000)⟩⟩, ⟨.polynomial 35, [17, 91, 2], ⟨49, true, (385563/1000000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (385563/1000000)⟩, ⟨369, false, (549949/1000000)⟩, ⟨35, true, (592723/1000000)⟩, ⟨469, true, (4909/25000)⟩, ⟨347, true, (136551/1000000)⟩, ⟨367, true, (13741/125000)⟩, ⟨256, true, (216751/1000000)⟩, ⟨479, true, (189919/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [11, 10, 42], ⟨48, true, (492287/1000000)⟩⟩, ⟨.polynomial 37, [96, 93, 24], ⟨59, true, (378857/1000000)⟩⟩, ⟨.polynomial 90, [12, 47, 61], ⟨789, false, (331119/1000000)⟩⟩, ⟨.polynomial 91, [43, 91, 7], ⟨234, true, (199287/500000)⟩⟩, ⟨.polynomial 41, [44, 17, 16], ⟨235, true, (432823/1000000)⟩⟩, ⟨.polynomial 42, [45, 19, 80], ⟨239, true, (3747/8000)⟩⟩, ⟨.polynomial 44, [83, 81, 21], ⟨139, true, (91291/250000)⟩⟩, ⟨.polynomial 45, [12, 82, 26], ⟨369, true, (361249/1000000)⟩⟩]
def state38 : List Endpoint := [⟨369, true, (361249/1000000)⟩, ⟨139, true, (91291/250000)⟩, ⟨239, true, (3747/8000)⟩, ⟨235, true, (432823/1000000)⟩, ⟨234, true, (199287/500000)⟩, ⟨789, false, (331119/1000000)⟩, ⟨59, true, (378857/1000000)⟩, ⟨48, true, (492287/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 94, [4], ⟨123, true, (199287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [74, 1, 101, 37, 36, 68], ⟨68, false, (192743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [75, 2, 102, 38, 106, 94, 82], ⟨456, true, (65883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [76, 3, 103, 39, 11, 92], ⟨469, true, (199917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [77, 87, 57, 53, 78, 10], ⟨57, false, (226779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [78, 88, 58, 54, 109, 97, 85], ⟨457, true, (57867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [79, 89, 59, 55, 13, 96, 31], ⟨478, true, (19403/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [77, 31, 109, 110, 58, 28, 49], ⟨267, true, (158441/1000000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (158441/1000000)⟩, ⟨478, true, (19403/125000)⟩, ⟨457, true, (57867/500000)⟩, ⟨57, false, (226779/500000)⟩, ⟨469, true, (199917/1000000)⟩, ⟨456, true, (65883/500000)⟩, ⟨68, false, (192743/500000)⟩, ⟨123, true, (199287/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [78, 32, 110, 111, 27, 2, 25], ⟨467, true, (5791/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [77, 40, 109, 112, 116, 12, 11], ⟨236, true, (193779/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [54, 37, 110, 64, 55, 93], ⟨367, false, (51571/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [55, 38, 111, 65, 78, 16], ⟨689, false, (598407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [78, 24, 108, 60, 49, 22, 116], ⟨57, true, (246517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [79, 25, 109, 61, 107, 14, 45], ⟨179, true, (22449/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [79, 34, 35, 62, 120, 50, 117], ⟨67, true, (109093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [80, 35, 36, 63, 120, 62, 21], ⟨79, true, (376969/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (376969/1000000)⟩, ⟨67, true, (109093/1000000)⟩, ⟨179, true, (22449/125000)⟩, ⟨57, true, (246517/1000000)⟩, ⟨689, false, (598407/1000000)⟩, ⟨367, false, (51571/250000)⟩, ⟨236, true, (193779/1000000)⟩, ⟨467, true, (5791/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨79, true, (376969/1000000)⟩, ⟨67, true, (109093/1000000)⟩, ⟨179, true, (22449/125000)⟩, ⟨57, true, (246517/1000000)⟩, ⟨689, false, (598407/1000000)⟩, ⟨367, false, (51571/250000)⟩, ⟨236, true, (193779/1000000)⟩, ⟨467, true, (5791/40000)⟩, ⟨267, true, (158441/1000000)⟩, ⟨478, true, (19403/125000)⟩, ⟨457, true, (57867/500000)⟩, ⟨57, false, (226779/500000)⟩, ⟨469, true, (199917/1000000)⟩, ⟨456, true, (65883/500000)⟩, ⟨68, false, (192743/500000)⟩, ⟨123, true, (199287/500000)⟩, ⟨369, true, (361249/1000000)⟩, ⟨239, true, (3747/8000)⟩, ⟨59, true, (378857/1000000)⟩, ⟨369, false, (549949/1000000)⟩, ⟨347, true, (136551/1000000)⟩, ⟨367, true, (13741/125000)⟩, ⟨256, true, (216751/1000000)⟩, ⟨278, true, (36079/250000)⟩, ⟨78, true, (2722/15625)⟩, ⟨47, true, (20641/125000)⟩, ⟨357, true, (67833/500000)⟩, ⟨257, true, (64067/500000)⟩, ⟨279, true, (12897/62500)⟩, ⟨489, true, (16069/100000)⟩, ⟨46, true, (96203/1000000)⟩, ⟨589, true, (29617/200000)⟩, ⟨789, true, (34413/250000)⟩, ⟨569, true, (192857/1000000)⟩, ⟨138, true, (8109/62500)⟩, ⟨389, true, (58781/500000)⟩, ⟨38, true, (103723/1000000)⟩, ⟨36, true, (187573/1000000)⟩, ⟨568, true, (439287/1000000)⟩, ⟨468, true, (194679/500000)⟩, ⟨39, true, (722999/1000000)⟩, ⟨237, true, (169023/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 25, 28, 29, 30, 32, 34, 35, 36, 37, 38, 41, 42, 44, 46, 47, 49, 50, 51, 52, 54, 55, 63, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [47, 26, 27, 41, 75, 16, 33], ⟨679, true, (80531/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [46, 10, 24, 78, 23, 14, 39], ⟨567, true, (97543/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [46, 61, 77, 78, 82, 36, 37], ⟨368, true, (104401/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [22, 2, 68, 24, 91, 90, 89], ⟨27, true, (130179/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [23, 3, 69, 25, 76, 43, 33], ⟨478, true, (78323/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [24, 4, 70, 26, 74, 43, 36], ⟨578, true, (16257/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 38, 5, 64, 43, 42, 46], ⟨37, true, (109627/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 39, 6, 65, 13, 87, 24], ⟨237, true, (4363/25000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (4363/25000)⟩, ⟨37, true, (109627/500000)⟩, ⟨578, true, (16257/100000)⟩, ⟨478, true, (78323/500000)⟩, ⟨27, true, (130179/1000000)⟩, ⟨368, true, (104401/1000000)⟩, ⟨567, true, (97543/500000)⟩, ⟨679, true, (80531/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [9, 29], ⟨39, true, (725871/1000000)⟩⟩, ⟨.polynomial 49, [10, 67], ⟨89, true, (708943/1000000)⟩⟩, ⟨.polynomial 50, [3, 35, 30], ⟨34, true, (520933/1000000)⟩⟩, ⟨.polynomial 51, [4, 14, 37], ⟨35, true, (601437/1000000)⟩⟩, ⟨.polynomial 83, [67, 12, 77], ⟨37, false, (360553/1000000)⟩⟩, ⟨.polynomial 83, [68, 6, 78], ⟨79, false, (129567/250000)⟩⟩, ⟨.polynomial 53, [44, 95, 26], ⟨49, true, (1216/3125)⟩⟩, ⟨.polynomial 54, [18, 39, 9], ⟨58, true, (116659/200000)⟩⟩]
def state42 : List Endpoint := [⟨58, true, (116659/200000)⟩, ⟨49, true, (1216/3125)⟩, ⟨79, false, (129567/250000)⟩, ⟨37, false, (360553/1000000)⟩, ⟨35, true, (601437/1000000)⟩, ⟨34, true, (520933/1000000)⟩, ⟨89, true, (708943/1000000)⟩, ⟨39, true, (725871/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [8, 93, 36], ⟨234, true, (404071/1000000)⟩⟩, ⟨.polynomial 56, [9, 45, 82], ⟨239, true, (29617/62500)⟩⟩, ⟨.polynomial 57, [94, 26, 78], ⟨127, true, (344441/1000000)⟩⟩, ⟨.polynomial 58, [45, 40, 17], ⟨356, true, (11017/25000)⟩⟩, ⟨.polynomial 59, [87, 85, 22], ⟨139, true, (45699/125000)⟩⟩, ⟨.polynomial 84, [42, 86, 20], ⟨369, true, (36399/100000)⟩⟩, ⟨.polynomial 60, [29, 17, 80], ⟨468, true, (394421/1000000)⟩⟩, ⟨.polynomial 61, [21, 17, 81], ⟨568, true, (14083/31250)⟩⟩]
def state43 : List Endpoint := [⟨568, true, (14083/31250)⟩, ⟨468, true, (394421/1000000)⟩, ⟨369, true, (36399/100000)⟩, ⟨139, true, (45699/125000)⟩, ⟨356, true, (11017/25000)⟩, ⟨127, true, (344441/1000000)⟩, ⟨239, true, (29617/62500)⟩, ⟨234, true, (404071/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [82, 23, 56], ⟨689, true, (195857/500000)⟩⟩, ⟨.polynomial 63, [113, 10, 111, 14, 80], ⟨24, true, (218571/1000000)⟩⟩, ⟨.polynomial 1, [114, 44, 112, 14, 81], ⟨25, true, (122233/500000)⟩⟩, ⟨.polynomial 2, [115, 17, 113, 63, 82], ⟨28, true, (114229/1000000)⟩⟩, ⟨.polynomial 85, [21, 109, 19, 29, 14], ⟨36, true, (24017/125000)⟩⟩, ⟨.polynomial 4, [113, 19, 13, 110, 79], ⟨68, true, (18209/100000)⟩⟩, ⟨.polynomial 6, [118, 65, 21, 110, 76], ⟨38, true, (10417/100000)⟩⟩, ⟨.polynomial 7, [0, 102, 22, 103, 88], ⟨389, true, (118041/1000000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (118041/1000000)⟩, ⟨38, true, (10417/100000)⟩, ⟨68, true, (18209/100000)⟩, ⟨36, true, (24017/125000)⟩, ⟨28, true, (114229/1000000)⟩, ⟨25, true, (122233/500000)⟩, ⟨24, true, (218571/1000000)⟩, ⟨689, true, (195857/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 8, [47, 104, 112, 105, 80], ⟨138, true, (6571/50000)⟩⟩, ⟨.polynomial 86, [117, 8, 114, 9, 47], ⟨569, true, (8129/40000)⟩⟩, ⟨.polynomial 87, [58, 99, 34, 100, 21], ⟨789, true, (142169/1000000)⟩⟩, ⟨.polynomial 101, [27, 93, 43, 101, 40], ⟨278, true, (15011/100000)⟩⟩, ⟨.polynomial 14, [27, 98, 54, 107, 89], ⟨359, true, (8543/40000)⟩⟩, ⟨.polynomial 17, [55, 66, 27, 99, 90], ⟨589, true, (153461/1000000)⟩⟩, ⟨.polynomial 67, [96, 56, 3, 122, 13, 41, 89], ⟨679, true, (82727/500000)⟩⟩, ⟨.polynomial 95, [113, 122, 103, 10, 112, 123, 82], ⟨46, true, (19369/200000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (19369/200000)⟩, ⟨679, true, (82727/500000)⟩, ⟨589, true, (153461/1000000)⟩, ⟨359, true, (8543/40000)⟩, ⟨278, true, (15011/100000)⟩, ⟨789, true, (142169/1000000)⟩, ⟨569, true, (8129/40000)⟩, ⟨138, true, (6571/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨46, true, (19369/200000)⟩, ⟨679, true, (82727/500000)⟩, ⟨589, true, (153461/1000000)⟩, ⟨359, true, (8543/40000)⟩, ⟨278, true, (15011/100000)⟩, ⟨789, true, (142169/1000000)⟩, ⟨569, true, (8129/40000)⟩, ⟨138, true, (6571/50000)⟩, ⟨389, true, (118041/1000000)⟩, ⟨38, true, (10417/100000)⟩, ⟨68, true, (18209/100000)⟩, ⟨36, true, (24017/125000)⟩, ⟨28, true, (114229/1000000)⟩, ⟨25, true, (122233/500000)⟩, ⟨24, true, (218571/1000000)⟩, ⟨568, true, (14083/31250)⟩, ⟨468, true, (394421/1000000)⟩, ⟨369, true, (36399/100000)⟩, ⟨139, true, (45699/125000)⟩, ⟨356, true, (11017/25000)⟩, ⟨127, true, (344441/1000000)⟩, ⟨239, true, (29617/62500)⟩, ⟨234, true, (404071/1000000)⟩, ⟨58, true, (116659/200000)⟩, ⟨79, false, (129567/250000)⟩, ⟨37, false, (360553/1000000)⟩, ⟨34, true, (520933/1000000)⟩, ⟨39, true, (725871/1000000)⟩, ⟨237, true, (4363/25000)⟩, ⟨37, true, (109627/500000)⟩, ⟨478, true, (78323/500000)⟩, ⟨27, true, (130179/1000000)⟩, ⟨368, true, (104401/1000000)⟩, ⟨79, true, (376969/1000000)⟩, ⟨67, true, (109093/1000000)⟩, ⟨57, true, (246517/1000000)⟩, ⟨689, false, (598407/1000000)⟩, ⟨457, true, (57867/500000)⟩, ⟨57, false, (226779/500000)⟩, ⟨59, true, (378857/1000000)⟩, ⟨369, false, (549949/1000000)⟩, ⟨347, true, (136551/1000000)⟩, ⟨78, true, (2722/15625)⟩, ⟨47, true, (20641/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 37, 40, 41, 43, 44, 50, 51, 58, 59, 60, 64, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 96, [65, 33, 2, 43, 64, 42, 38], ⟨489, true, (168887/1000000)⟩⟩, ⟨.polynomial 97, [82, 43, 38, 13, 80, 24, 57], ⟨257, true, (129777/1000000)⟩⟩, ⟨.polynomial 68, [74, 85, 72, 41, 21, 86, 59], ⟨156, true, (151081/1000000)⟩⟩, ⟨.polynomial 69, [6, 17, 42, 25, 30, 84, 61], ⟨249, true, (18587/50000)⟩⟩, ⟨.polynomial 21, [73, 0, 71, 84, 22, 83, 54], ⟨179, true, (45299/250000)⟩⟩, ⟨.polynomial 98, [8, 36, 44, 33, 32, 3, 63], ⟨279, true, (21463/100000)⟩⟩, ⟨.polynomial 73, [29, 73, 8, 35, 45, 74, 57], ⟨357, true, (35119/250000)⟩⟩, ⟨.polynomial 74, [21, 74, 86, 34, 38, 80, 55], ⟨47, true, (1331/8000)⟩⟩]
def state46 : List Endpoint := [⟨47, true, (1331/8000)⟩, ⟨357, true, (35119/250000)⟩, ⟨279, true, (21463/100000)⟩, ⟨179, true, (45299/250000)⟩, ⟨249, true, (18587/50000)⟩, ⟨156, true, (151081/1000000)⟩, ⟨257, true, (129777/1000000)⟩, ⟨489, true, (168887/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 28, [42, 16, 68, 35, 18, 75, 48], ⟨78, true, (176957/1000000)⟩⟩, ⟨.polynomial 29, [89, 76, 29, 82, 88, 27, 57], ⟨147, true, (61121/250000)⟩⟩, ⟨.polynomial 75, [13, 2, 49, 51, 37, 47, 68], ⟨479, true, (12213/62500)⟩⟩, ⟨.polynomial 89, [101, 17, 32, 97, 99, 30, 68], ⟨256, true, (223859/1000000)⟩⟩, ⟨.polynomial 32, [21, 13, 20, 46, 39, 72, 63], ⟨367, true, (55687/500000)⟩⟩, ⟨.polynomial 77, [2, 45, 80, 29, 86, 73, 49], ⟨347, true, (70047/500000)⟩⟩, ⟨.polynomial 100, [40, 20, 90, 97, 101, 31, 72], ⟨469, true, (10313/50000)⟩⟩, ⟨.polynomial 79, [44, 50, 8], ⟨35, true, (606247/1000000)⟩⟩]
def state47 : List Endpoint := [⟨35, true, (606247/1000000)⟩, ⟨469, true, (10313/50000)⟩, ⟨347, true, (70047/500000)⟩, ⟨367, true, (55687/500000)⟩, ⟨256, true, (223859/1000000)⟩, ⟨479, true, (12213/62500)⟩, ⟨147, true, (61121/250000)⟩, ⟨78, true, (176957/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [27, 73, 99], ⟨369, false, (272693/500000)⟩⟩, ⟨.polynomial 35, [17, 100, 2], ⟨49, true, (79221/200000)⟩⟩, ⟨.polynomial 36, [10, 9, 48], ⟨48, true, (249989/500000)⟩⟩, ⟨.polynomial 37, [105, 102, 25], ⟨59, true, (15569/40000)⟩⟩, ⟨.polynomial 90, [11, 53, 71], ⟨789, false, (322569/1000000)⟩⟩, ⟨.polynomial 91, [49, 100, 7], ⟨234, true, (203807/500000)⟩⟩, ⟨.polynomial 41, [50, 20, 15], ⟨235, true, (444773/1000000)⟩⟩, ⟨.polynomial 42, [51, 17, 90], ⟨239, true, (9643/20000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (9643/20000)⟩, ⟨235, true, (444773/1000000)⟩, ⟨234, true, (203807/500000)⟩, ⟨789, false, (322569/1000000)⟩, ⟨59, true, (15569/40000)⟩, ⟨48, true, (249989/500000)⟩, ⟨49, true, (79221/200000)⟩, ⟨369, false, (272693/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [93, 91, 19], ⟨139, true, (91799/250000)⟩⟩, ⟨.polynomial 45, [12, 92, 26], ⟨369, true, (92457/250000)⟩⟩, ⟨.polynomial 94, [4], ⟨123, true, (203807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [84, 1, 110, 38, 36, 78], ⟨68, false, (376383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [85, 2, 111, 39, 115, 104, 92], ⟨456, true, (26521/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [86, 3, 112, 40, 11, 102], ⟨469, true, (104297/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [87, 97, 63, 59, 88, 10], ⟨57, false, (222101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [88, 98, 64, 60, 118, 107, 95], ⟨457, true, (115947/1000000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (115947/1000000)⟩, ⟨57, false, (222101/500000)⟩, ⟨469, true, (104297/500000)⟩, ⟨456, true, (26521/200000)⟩, ⟨68, false, (376383/1000000)⟩, ⟨123, true, (203807/500000)⟩, ⟨369, true, (92457/250000)⟩, ⟨139, true, (91799/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [89, 99, 65, 61, 13, 106, 31], ⟨478, true, (79303/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [87, 30, 118, 119, 64, 31, 53], ⟨267, true, (160117/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [88, 31, 119, 120, 26, 2, 24], ⟨467, true, (145603/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [87, 41, 118, 121, 125, 12, 11], ⟨236, true, (49351/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [60, 37, 119, 70, 61, 103], ⟨367, false, (3131/15625)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [61, 38, 120, 71, 88, 16], ⟨689, false, (296299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [88, 24, 117, 66, 51, 22, 125], ⟨57, true, (250041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [88, 32, 37, 67, 128, 50, 125], ⟨67, true, (55043/500000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (55043/500000)⟩, ⟨57, true, (250041/1000000)⟩, ⟨689, false, (296299/500000)⟩, ⟨367, false, (3131/15625)⟩, ⟨236, true, (49351/250000)⟩, ⟨467, true, (145603/1000000)⟩, ⟨267, true, (160117/1000000)⟩, ⟨478, true, (79303/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨67, true, (55043/500000)⟩, ⟨57, true, (250041/1000000)⟩, ⟨689, false, (296299/500000)⟩, ⟨367, false, (3131/15625)⟩, ⟨236, true, (49351/250000)⟩, ⟨467, true, (145603/1000000)⟩, ⟨267, true, (160117/1000000)⟩, ⟨478, true, (79303/500000)⟩, ⟨457, true, (115947/1000000)⟩, ⟨57, false, (222101/500000)⟩, ⟨469, true, (104297/500000)⟩, ⟨456, true, (26521/200000)⟩, ⟨68, false, (376383/1000000)⟩, ⟨123, true, (203807/500000)⟩, ⟨369, true, (92457/250000)⟩, ⟨139, true, (91799/250000)⟩, ⟨239, true, (9643/20000)⟩, ⟨59, true, (15569/40000)⟩, ⟨369, false, (272693/500000)⟩, ⟨347, true, (70047/500000)⟩, ⟨367, true, (55687/500000)⟩, ⟨256, true, (223859/1000000)⟩, ⟨78, true, (176957/1000000)⟩, ⟨47, true, (1331/8000)⟩, ⟨357, true, (35119/250000)⟩, ⟨279, true, (21463/100000)⟩, ⟨257, true, (129777/1000000)⟩, ⟨489, true, (168887/1000000)⟩, ⟨46, true, (19369/200000)⟩, ⟨589, true, (153461/1000000)⟩, ⟨278, true, (15011/100000)⟩, ⟨789, true, (142169/1000000)⟩, ⟨569, true, (8129/40000)⟩, ⟨138, true, (6571/50000)⟩, ⟨389, true, (118041/1000000)⟩, ⟨38, true, (10417/100000)⟩, ⟨36, true, (24017/125000)⟩, ⟨568, true, (14083/31250)⟩, ⟨468, true, (394421/1000000)⟩, ⟨39, true, (725871/1000000)⟩, ⟨237, true, (4363/25000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 23, 26, 27, 28, 31, 32, 33, 34, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 51, 55, 56, 67, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [46, 24, 26, 40, 85, 39, 17], ⟨79, true, (95391/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [47, 25, 27, 41, 75, 15, 33], ⟨679, true, (166257/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [46, 9, 32, 78, 23, 13, 39], ⟨567, true, (199351/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [46, 61, 77, 78, 82, 36, 37], ⟨368, true, (52401/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [22, 2, 68, 24, 91, 90, 89], ⟨27, true, (130983/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [23, 3, 69, 25, 76, 43, 32], ⟨478, true, (31979/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [24, 4, 70, 26, 74, 43, 35], ⟨578, true, (83167/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 38, 5, 64, 43, 42, 46], ⟨37, true, (222841/1000000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (222841/1000000)⟩, ⟨578, true, (83167/500000)⟩, ⟨478, true, (31979/200000)⟩, ⟨27, true, (130983/1000000)⟩, ⟨368, true, (52401/500000)⟩, ⟨567, true, (199351/1000000)⟩, ⟨679, true, (166257/1000000)⟩, ⟨79, true, (95391/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 39, 6, 65, 12, 87, 24], ⟨237, true, (179119/1000000)⟩⟩, ⟨.polynomial 48, [9, 29], ⟨39, true, (72831/100000)⟩⟩, ⟨.polynomial 49, [10, 67], ⟨89, true, (44371/62500)⟩⟩, ⟨.polynomial 50, [3, 34, 30], ⟨34, true, (52931/100000)⟩⟩, ⟨.polynomial 51, [4, 13, 36], ⟨35, true, (306679/500000)⟩⟩, ⟨.polynomial 83, [67, 12, 77], ⟨37, false, (177979/500000)⟩⟩, ⟨.polynomial 83, [68, 6, 78], ⟨79, false, (514681/1000000)⟩⟩, ⟨.polynomial 52, [38, 37, 9], ⟨48, true, (503227/1000000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (503227/1000000)⟩, ⟨79, false, (514681/1000000)⟩, ⟨37, false, (177979/500000)⟩, ⟨35, true, (306679/500000)⟩, ⟨34, true, (52931/100000)⟩, ⟨89, true, (44371/62500)⟩, ⟨39, true, (72831/100000)⟩, ⟨237, true, (179119/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [44, 96, 26], ⟨49, true, (398439/1000000)⟩⟩, ⟨.polynomial 54, [18, 39, 10], ⟨58, true, (148333/250000)⟩⟩, ⟨.polynomial 55, [9, 94, 37], ⟨234, true, (412213/1000000)⟩⟩, ⟨.polynomial 56, [10, 44, 83], ⟨239, true, (486749/1000000)⟩⟩, ⟨.polynomial 57, [95, 26, 79], ⟨127, true, (346117/1000000)⟩⟩, ⟨.polynomial 58, [45, 41, 18], ⟨356, true, (451201/1000000)⟩⟩, ⟨.polynomial 84, [42, 86, 20], ⟨369, true, (370631/1000000)⟩⟩, ⟨.polynomial 60, [28, 17, 80], ⟨468, true, (199249/500000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (199249/500000)⟩, ⟨369, true, (370631/1000000)⟩, ⟨356, true, (451201/1000000)⟩, ⟨127, true, (346117/1000000)⟩, ⟨239, true, (486749/1000000)⟩, ⟨234, true, (412213/1000000)⟩, ⟨58, true, (148333/250000)⟩, ⟨49, true, (398439/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [21, 17, 81], ⟨568, true, (91737/200000)⟩⟩, ⟨.polynomial 62, [82, 23, 56], ⟨689, true, (200713/500000)⟩⟩, ⟨.polynomial 63, [113, 9, 111, 14, 80], ⟨24, true, (222429/1000000)⟩⟩, ⟨.polynomial 1, [114, 44, 112, 14, 81], ⟨25, true, (7801/31250)⟩⟩, ⟨.polynomial 2, [115, 17, 113, 63, 82], ⟨28, true, (114491/1000000)⟩⟩, ⟨.polynomial 85, [21, 109, 19, 29, 14], ⟨36, true, (39209/200000)⟩⟩, ⟨.polynomial 102, [30, 19, 110, 52, 15], ⟨68, true, (11489/62500)⟩⟩, ⟨.polynomial 6, [118, 65, 21, 110, 76], ⟨38, true, (104531/1000000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (104531/1000000)⟩, ⟨68, true, (11489/62500)⟩, ⟨36, true, (39209/200000)⟩, ⟨28, true, (114491/1000000)⟩, ⟨25, true, (7801/31250)⟩, ⟨24, true, (222429/1000000)⟩, ⟨689, true, (200713/500000)⟩, ⟨568, true, (91737/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 7, [0, 102, 22, 103, 88], ⟨389, true, (59221/500000)⟩⟩, ⟨.polynomial 8, [46, 104, 112, 105, 80], ⟨138, true, (66347/500000)⟩⟩, ⟨.polynomial 86, [117, 8, 114, 9, 46], ⟨569, true, (212523/1000000)⟩⟩, ⟨.polynomial 87, [57, 99, 34, 100, 21], ⟨789, true, (72961/500000)⟩⟩, ⟨.polynomial 101, [27, 93, 42, 101, 39], ⟨278, true, (78721/500000)⟩⟩, ⟨.polynomial 14, [27, 98, 54, 107, 89], ⟨359, true, (217459/1000000)⟩⟩, ⟨.polynomial 17, [55, 65, 27, 99, 90], ⟨589, true, (3189/20000)⟩⟩, ⟨.polynomial 67, [96, 56, 3, 122, 13, 40, 89], ⟨679, true, (171297/1000000)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (171297/1000000)⟩, ⟨589, true, (3189/20000)⟩, ⟨359, true, (217459/1000000)⟩, ⟨278, true, (78721/500000)⟩, ⟨789, true, (72961/500000)⟩, ⟨569, true, (212523/1000000)⟩, ⟨138, true, (66347/500000)⟩, ⟨389, true, (59221/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨679, true, (171297/1000000)⟩, ⟨589, true, (3189/20000)⟩, ⟨359, true, (217459/1000000)⟩, ⟨278, true, (78721/500000)⟩, ⟨789, true, (72961/500000)⟩, ⟨569, true, (212523/1000000)⟩, ⟨138, true, (66347/500000)⟩, ⟨389, true, (59221/500000)⟩, ⟨38, true, (104531/1000000)⟩, ⟨68, true, (11489/62500)⟩, ⟨36, true, (39209/200000)⟩, ⟨28, true, (114491/1000000)⟩, ⟨25, true, (7801/31250)⟩, ⟨24, true, (222429/1000000)⟩, ⟨568, true, (91737/200000)⟩, ⟨468, true, (199249/500000)⟩, ⟨369, true, (370631/1000000)⟩, ⟨356, true, (451201/1000000)⟩, ⟨127, true, (346117/1000000)⟩, ⟨239, true, (486749/1000000)⟩, ⟨234, true, (412213/1000000)⟩, ⟨58, true, (148333/250000)⟩, ⟨49, true, (398439/1000000)⟩, ⟨48, true, (503227/1000000)⟩, ⟨79, false, (514681/1000000)⟩, ⟨37, false, (177979/500000)⟩, ⟨34, true, (52931/100000)⟩, ⟨39, true, (72831/100000)⟩, ⟨237, true, (179119/1000000)⟩, ⟨37, true, (222841/1000000)⟩, ⟨478, true, (31979/200000)⟩, ⟨27, true, (130983/1000000)⟩, ⟨368, true, (52401/500000)⟩, ⟨79, true, (95391/250000)⟩, ⟨67, true, (55043/500000)⟩, ⟨57, true, (250041/1000000)⟩, ⟨689, false, (296299/500000)⟩, ⟨457, true, (115947/1000000)⟩, ⟨57, false, (222101/500000)⟩, ⟨139, true, (91799/250000)⟩, ⟨59, true, (15569/40000)⟩, ⟨369, false, (272693/500000)⟩, ⟨78, true, (176957/1000000)⟩, ⟨47, true, (1331/8000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 39, 40, 41, 42, 48, 49, 55, 57, 58, 62, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 95, [76, 85, 66, 10, 75, 86, 45], ⟨46, true, (24349/250000)⟩⟩, ⟨.polynomial 96, [66, 34, 2, 44, 65, 43, 39], ⟨489, true, (35331/200000)⟩⟩, ⟨.polynomial 97, [83, 44, 39, 13, 81, 23, 58], ⟨257, true, (32931/250000)⟩⟩, ⟨.polynomial 68, [75, 86, 73, 43, 20, 87, 60], ⟨156, true, (7671/50000)⟩⟩, ⟨.polynomial 69, [6, 17, 44, 24, 31, 85, 62], ⟨249, true, (23909/62500)⟩⟩, ⟨.polynomial 21, [74, 0, 72, 85, 44, 84, 55], ⟨179, true, (5717/31250)⟩⟩, ⟨.polynomial 98, [8, 37, 46, 34, 33, 3, 64], ⟨279, true, (55373/250000)⟩⟩, ⟨.polynomial 103, [30, 74, 5, 36, 29, 75, 58], ⟨347, true, (140583/1000000)⟩⟩]
def state56 : List Endpoint := [⟨347, true, (140583/1000000)⟩, ⟨279, true, (55373/250000)⟩, ⟨179, true, (5717/31250)⟩, ⟨249, true, (23909/62500)⟩, ⟨156, true, (7671/50000)⟩, ⟨257, true, (32931/250000)⟩, ⟨489, true, (35331/200000)⟩, ⟨46, true, (24349/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 73, [29, 75, 9, 37, 48, 76, 59], ⟨357, true, (18099/125000)⟩⟩, ⟨.polynomial 74, [22, 76, 88, 36, 40, 82, 57], ⟨47, true, (8373/50000)⟩⟩, ⟨.polynomial 28, [44, 17, 70, 37, 19, 77, 51], ⟨78, true, (35889/200000)⟩⟩, ⟨.polynomial 29, [91, 78, 29, 84, 90, 50, 59], ⟨147, true, (122661/500000)⟩⟩, ⟨.polynomial 75, [14, 2, 52, 4, 39, 49, 70], ⟨479, true, (626/3125)⟩⟩, ⟨.polynomial 89, [103, 18, 32, 99, 101, 30, 70], ⟨256, true, (57469/250000)⟩⟩, ⟨.polynomial 32, [22, 14, 21, 48, 41, 74, 65], ⟨367, true, (56291/500000)⟩⟩, ⟨.polynomial 77, [2, 47, 82, 30, 88, 75, 51], ⟨347, true, (35777/250000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (35777/250000)⟩, ⟨367, true, (56291/500000)⟩, ⟨256, true, (57469/250000)⟩, ⟨479, true, (626/3125)⟩, ⟨147, true, (122661/500000)⟩, ⟨78, true, (35889/200000)⟩, ⟨47, true, (8373/50000)⟩, ⟨357, true, (18099/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 100, [42, 21, 92, 99, 103, 32, 74], ⟨469, true, (215137/1000000)⟩⟩, ⟨.polynomial 79, [46, 52, 8], ⟨35, true, (308837/500000)⟩⟩, ⟨.polynomial 34, [28, 75, 101], ⟨369, false, (541477/1000000)⟩⟩, ⟨.polynomial 35, [18, 102, 2], ⟨49, true, (405533/1000000)⟩⟩, ⟨.polynomial 36, [10, 9, 50], ⟨48, true, (1267/2500)⟩⟩, ⟨.polynomial 104, [107, 106, 17], ⟨15, true, (16971/50000)⟩⟩, ⟨.polynomial 37, [108, 105, 27], ⟨59, true, (398523/1000000)⟩⟩, ⟨.polynomial 90, [12, 56, 74], ⟨789, false, (157743/500000)⟩⟩]
def state58 : List Endpoint := [⟨789, false, (157743/500000)⟩, ⟨59, true, (398523/1000000)⟩, ⟨15, true, (16971/50000)⟩, ⟨48, true, (1267/2500)⟩, ⟨49, true, (405533/1000000)⟩, ⟨369, false, (541477/1000000)⟩, ⟨35, true, (308837/500000)⟩, ⟨469, true, (215137/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [52, 21, 15], ⟨235, true, (91127/200000)⟩⟩, ⟨.polynomial 42, [53, 18, 92], ⟨239, true, (493611/1000000)⟩⟩, ⟨.polynomial 105, [12, 104, 22], ⟨125, true, (59537/125000)⟩⟩, ⟨.polynomial 44, [96, 94, 21], ⟨139, true, (23059/62500)⟩⟩, ⟨.polynomial 45, [13, 95, 28], ⟨369, true, (376879/1000000)⟩⟩, ⟨.polynomial 80, [89, 29, 33], ⟨689, true, (410219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [87, 1, 113, 40, 38, 81], ⟨68, false, (368901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [88, 2, 114, 41, 118, 107, 95], ⟨456, true, (26659/200000)⟩⟩]
def state59 : List Endpoint := [⟨456, true, (26659/200000)⟩, ⟨68, false, (368901/1000000)⟩, ⟨689, true, (410219/1000000)⟩, ⟨369, true, (376879/1000000)⟩, ⟨139, true, (23059/62500)⟩, ⟨125, true, (59537/125000)⟩, ⟨239, true, (493611/1000000)⟩, ⟨235, true, (91127/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [89, 3, 115, 42, 12, 105], ⟨469, true, (43247/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [90, 100, 66, 62, 120, 109, 97], ⟨457, true, (23223/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [91, 101, 67, 63, 13, 108, 32], ⟨478, true, (80891/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [89, 31, 120, 121, 66, 32, 53], ⟨267, true, (80701/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [90, 32, 121, 122, 26, 2, 24], ⟨467, true, (146257/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [89, 42, 120, 123, 127, 12, 11], ⟨236, true, (4011/20000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [62, 38, 121, 72, 63, 105], ⟨367, false, (19561/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [63, 39, 122, 73, 90, 15], ⟨689, false, (587649/1000000)⟩⟩]
def state60 : List Endpoint := [⟨689, false, (587649/1000000)⟩, ⟨367, false, (19561/100000)⟩, ⟨236, true, (4011/20000)⟩, ⟨467, true, (146257/1000000)⟩, ⟨267, true, (80701/500000)⟩, ⟨478, true, (80891/500000)⟩, ⟨457, true, (23223/200000)⟩, ⟨469, true, (43247/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨689, false, (587649/1000000)⟩, ⟨367, false, (19561/100000)⟩, ⟨236, true, (4011/20000)⟩, ⟨467, true, (146257/1000000)⟩, ⟨267, true, (80701/500000)⟩, ⟨478, true, (80891/500000)⟩, ⟨457, true, (23223/200000)⟩, ⟨469, true, (43247/200000)⟩, ⟨456, true, (26659/200000)⟩, ⟨68, false, (368901/1000000)⟩, ⟨689, true, (410219/1000000)⟩, ⟨369, true, (376879/1000000)⟩, ⟨139, true, (23059/62500)⟩, ⟨125, true, (59537/125000)⟩, ⟨239, true, (493611/1000000)⟩, ⟨59, true, (398523/1000000)⟩, ⟨15, true, (16971/50000)⟩, ⟨369, false, (541477/1000000)⟩, ⟨35, true, (308837/500000)⟩, ⟨347, true, (35777/250000)⟩, ⟨367, true, (56291/500000)⟩, ⟨256, true, (57469/250000)⟩, ⟨479, true, (626/3125)⟩, ⟨78, true, (35889/200000)⟩, ⟨47, true, (8373/50000)⟩, ⟨357, true, (18099/125000)⟩, ⟨279, true, (55373/250000)⟩, ⟨257, true, (32931/250000)⟩, ⟨489, true, (35331/200000)⟩, ⟨46, true, (24349/250000)⟩, ⟨679, true, (171297/1000000)⟩, ⟨589, true, (3189/20000)⟩, ⟨278, true, (78721/500000)⟩, ⟨789, true, (72961/500000)⟩, ⟨138, true, (66347/500000)⟩, ⟨389, true, (59221/500000)⟩, ⟨38, true, (104531/1000000)⟩, ⟨36, true, (39209/200000)⟩, ⟨25, true, (7801/31250)⟩, ⟨568, true, (91737/200000)⟩, ⟨468, true, (199249/500000)⟩, ⟨39, true, (72831/100000)⟩, ⟨237, true, (179119/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 50, 52, 54, 55, 67, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [49, 19, 78, 42, 38, 18, 86], ⟨57, true, (63273/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [50, 20, 79, 43, 14, 72, 66], ⟨157, true, (64309/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [50, 27, 29, 44, 90, 39, 87], ⟨67, true, (55513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 28, 30, 45, 90, 44, 18], ⟨79, true, (386031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [50, 9, 36, 82, 25, 12, 43], ⟨567, true, (10141/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 65, 81, 82, 86, 39, 40], ⟨368, true, (105113/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [23, 36, 72, 26, 95, 94, 93], ⟨27, true, (16459/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [24, 37, 73, 27, 80, 47, 35], ⟨478, true, (162863/1000000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (162863/1000000)⟩, ⟨27, true, (16459/125000)⟩, ⟨368, true, (105113/1000000)⟩, ⟨567, true, (10141/50000)⟩, ⟨79, true, (386031/1000000)⟩, ⟨67, true, (55513/500000)⟩, ⟨157, true, (64309/250000)⟩, ⟨57, true, (63273/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [25, 38, 74, 28, 78, 47, 39], ⟨578, true, (169623/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 42, 39, 68, 46, 45, 50], ⟨37, true, (225973/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [10, 43, 40, 69, 95, 62, 25], ⟨57, false, (433973/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 44, 41, 70, 13, 92, 25], ⟨237, true, (91553/500000)⟩⟩, ⟨.polynomial 48, [9, 32], ⟨39, true, (365229/500000)⟩⟩, ⟨.polynomial 50, [3, 37, 32], ⟨34, true, (536541/1000000)⟩⟩, ⟨.polynomial 51, [4, 13, 39], ⟨35, true, (623857/1000000)⟩⟩, ⟨.polynomial 83, [71, 11, 81], ⟨37, false, (351491/1000000)⟩⟩]
def state62 : List Endpoint := [⟨37, false, (351491/1000000)⟩, ⟨35, true, (623857/1000000)⟩, ⟨34, true, (536541/1000000)⟩, ⟨39, true, (365229/500000)⟩, ⟨237, true, (91553/500000)⟩, ⟨57, false, (433973/1000000)⟩, ⟨37, true, (225973/1000000)⟩, ⟨578, true, (169623/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 83, [72, 6, 82], ⟨79, false, (511549/1000000)⟩⟩, ⟨.polynomial 52, [41, 40, 9], ⟨48, true, (63721/125000)⟩⟩, ⟨.polynomial 53, [47, 100, 25], ⟨49, true, (406631/1000000)⟩⟩, ⟨.polynomial 54, [18, 42, 10], ⟨58, true, (7527/12500)⟩⟩, ⟨.polynomial 106, [43, 16, 53], ⟨89, true, (355699/500000)⟩⟩, ⟨.polynomial 56, [9, 47, 87], ⟨239, true, (248799/500000)⟩⟩, ⟨.polynomial 57, [99, 26, 83], ⟨127, true, (173701/500000)⟩⟩, ⟨.polynomial 58, [48, 43, 18], ⟨356, true, (230097/500000)⟩⟩]
def state63 : List Endpoint := [⟨356, true, (230097/500000)⟩, ⟨127, true, (173701/500000)⟩, ⟨239, true, (248799/500000)⟩, ⟨89, true, (355699/500000)⟩, ⟨58, true, (7527/12500)⟩, ⟨49, true, (406631/1000000)⟩, ⟨48, true, (63721/125000)⟩, ⟨79, false, (511549/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [27, 16, 83], ⟨468, true, (10053/25000)⟩⟩, ⟨.polynomial 61, [20, 16, 84], ⟨568, true, (465443/1000000)⟩⟩, ⟨.polynomial 1, [115, 41, 113, 11, 82], ⟨25, true, (1271/5000)⟩⟩, ⟨.polynomial 2, [116, 6, 114, 63, 83], ⟨28, true, (14347/125000)⟩⟩, ⟨.polynomial 85, [18, 110, 15, 25, 11], ⟨36, true, (199619/1000000)⟩⟩, ⟨.polynomial 102, [26, 8, 111, 52, 12], ⟨68, true, (11689/62500)⟩⟩, ⟨.polynomial 6, [119, 65, 17, 111, 77], ⟨38, true, (20969/200000)⟩⟩, ⟨.polynomial 7, [0, 103, 18, 104, 89], ⟨389, true, (118793/1000000)⟩⟩]
def state64 : List Endpoint := [⟨389, true, (118793/1000000)⟩, ⟨38, true, (20969/200000)⟩, ⟨68, true, (11689/62500)⟩, ⟨36, true, (199619/1000000)⟩, ⟨28, true, (14347/125000)⟩, ⟨25, true, (1271/5000)⟩, ⟨568, true, (465443/1000000)⟩, ⟨468, true, (10053/25000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨389, true, (118793/1000000)⟩, ⟨38, true, (20969/200000)⟩, ⟨68, true, (11689/62500)⟩, ⟨36, true, (199619/1000000)⟩, ⟨28, true, (14347/125000)⟩, ⟨25, true, (1271/5000)⟩, ⟨568, true, (465443/1000000)⟩, ⟨468, true, (10053/25000)⟩, ⟨356, true, (230097/500000)⟩, ⟨127, true, (173701/500000)⟩, ⟨239, true, (248799/500000)⟩, ⟨89, true, (355699/500000)⟩, ⟨58, true, (7527/12500)⟩, ⟨49, true, (406631/1000000)⟩, ⟨48, true, (63721/125000)⟩, ⟨79, false, (511549/1000000)⟩, ⟨37, false, (351491/1000000)⟩, ⟨34, true, (536541/1000000)⟩, ⟨39, true, (365229/500000)⟩, ⟨237, true, (91553/500000)⟩, ⟨57, false, (433973/1000000)⟩, ⟨37, true, (225973/1000000)⟩, ⟨478, true, (162863/1000000)⟩, ⟨27, true, (16459/125000)⟩, ⟨368, true, (105113/1000000)⟩, ⟨567, true, (10141/50000)⟩, ⟨79, true, (386031/1000000)⟩, ⟨67, true, (55513/500000)⟩, ⟨157, true, (64309/250000)⟩, ⟨57, true, (63273/250000)⟩, ⟨689, false, (587649/1000000)⟩, ⟨367, false, (19561/100000)⟩, ⟨267, true, (80701/500000)⟩, ⟨457, true, (23223/200000)⟩, ⟨68, false, (368901/1000000)⟩, ⟨689, true, (410219/1000000)⟩, ⟨369, true, (376879/1000000)⟩, ⟨139, true, (23059/62500)⟩, ⟨59, true, (398523/1000000)⟩, ⟨15, true, (16971/50000)⟩, ⟨369, false, (541477/1000000)⟩, ⟨479, true, (626/3125)⟩, ⟨78, true, (35889/200000)⟩, ⟨47, true, (8373/50000)⟩, ⟨489, true, (35331/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 41, 42, 43, 44, 47, 48, 49, 54, 55, 56, 60, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 86, [85, 35, 82, 6, 34], ⟨569, true, (110377/500000)⟩⟩, ⟨.polynomial 87, [43, 67, 27, 68, 17], ⟨789, true, (149617/1000000)⟩⟩, ⟨.polynomial 101, [21, 62, 34, 69, 33], ⟨278, true, (163791/1000000)⟩⟩, ⟨.polynomial 14, [21, 66, 41, 75, 58], ⟨359, true, (220937/1000000)⟩⟩, ⟨.polynomial 17, [42, 48, 15, 67, 59], ⟨589, true, (82631/500000)⟩⟩, ⟨.polynomial 107, [73, 43, 71, 44, 42, 34, 63], ⟨179, true, (184833/1000000)⟩⟩, ⟨.polynomial 67, [66, 44, 4, 91, 41, 35, 59], ⟨679, true, (44153/250000)⟩⟩, ⟨.polynomial 95, [82, 91, 72, 10, 81, 92, 53], ⟨46, true, (979/10000)⟩⟩]
def state65 : List Endpoint := [⟨46, true, (979/10000)⟩, ⟨679, true, (44153/250000)⟩, ⟨179, true, (184833/1000000)⟩, ⟨589, true, (82631/500000)⟩, ⟨359, true, (220937/1000000)⟩, ⟨278, true, (163791/1000000)⟩, ⟨789, true, (149617/1000000)⟩, ⟨569, true, (110377/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 96, [72, 34, 3, 51, 71, 50, 28], ⟨489, true, (184951/1000000)⟩⟩, ⟨.polynomial 97, [89, 51, 42, 13, 87, 21, 65], ⟨257, true, (133457/1000000)⟩⟩, ⟨.polynomial 108, [71, 48, 35, 93, 38, 92, 25], ⟨156, true, (15609/100000)⟩⟩, ⟨.polynomial 98, [7, 34, 49, 30, 29, 1, 69], ⟨279, true, (113833/500000)⟩⟩, ⟨.polynomial 103, [26, 78, 3, 33, 25, 79, 63], ⟨347, true, (144917/1000000)⟩⟩, ⟨.polynomial 73, [25, 79, 8, 34, 51, 80, 64], ⟨357, true, (148783/1000000)⟩⟩, ⟨.polynomial 28, [41, 14, 74, 32, 16, 80, 54], ⟨78, true, (181937/1000000)⟩⟩, ⟨.polynomial 29, [94, 81, 24, 87, 93, 52, 63], ⟨147, true, (246029/1000000)⟩⟩]
def state66 : List Endpoint := [⟨147, true, (246029/1000000)⟩, ⟨78, true, (181937/1000000)⟩, ⟨357, true, (148783/1000000)⟩, ⟨347, true, (144917/1000000)⟩, ⟨279, true, (113833/500000)⟩, ⟨156, true, (15609/100000)⟩, ⟨257, true, (133457/1000000)⟩, ⟨489, true, (184951/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 31, [105, 57, 34, 94, 103, 3, 64], ⟨47, true, (168653/1000000)⟩⟩, ⟨.polynomial 75, [13, 0, 55, 4, 35, 50, 75], ⟨479, true, (205171/1000000)⟩⟩, ⟨.polynomial 89, [107, 17, 28, 103, 105, 26, 75], ⟨256, true, (117517/500000)⟩⟩, ⟨.polynomial 32, [20, 12, 19, 46, 37, 79, 70], ⟨367, true, (56839/500000)⟩⟩, ⟨.polynomial 77, [2, 44, 86, 27, 92, 80, 50], ⟨347, true, (7293/50000)⟩⟩, ⟨.polynomial 100, [38, 20, 96, 103, 107, 57, 79], ⟨469, true, (223171/1000000)⟩⟩, ⟨.polynomial 79, [43, 51, 8], ⟨35, true, (78481/125000)⟩⟩, ⟨.polynomial 34, [26, 80, 105], ⟨369, false, (537903/1000000)⟩⟩]
def state67 : List Endpoint := [⟨369, false, (537903/1000000)⟩, ⟨35, true, (78481/125000)⟩, ⟨469, true, (223171/1000000)⟩, ⟨347, true, (7293/50000)⟩, ⟨367, true, (56839/500000)⟩, ⟨256, true, (117517/500000)⟩, ⟨479, true, (205171/1000000)⟩, ⟨47, true, (168653/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 35, [16, 106, 2], ⟨49, true, (414071/1000000)⟩⟩, ⟨.polynomial 36, [8, 10, 47], ⟨48, true, (513453/1000000)⟩⟩, ⟨.polynomial 104, [111, 110, 15], ⟨15, true, (34209/100000)⟩⟩, ⟨.polynomial 37, [112, 109, 26], ⟨59, true, (203377/500000)⟩⟩, ⟨.polynomial 90, [13, 54, 79], ⟨789, false, (308527/1000000)⟩⟩, ⟨.polynomial 41, [48, 19, 15], ⟨235, true, (232673/500000)⟩⟩, ⟨.polynomial 42, [49, 18, 96], ⟨239, true, (125943/250000)⟩⟩, ⟨.polynomial 105, [12, 108, 20], ⟨125, true, (121031/250000)⟩⟩]
def state68 : List Endpoint := [⟨125, true, (121031/250000)⟩, ⟨239, true, (125943/250000)⟩, ⟨235, true, (232673/500000)⟩, ⟨789, false, (308527/1000000)⟩, ⟨59, true, (203377/500000)⟩, ⟨15, true, (34209/100000)⟩, ⟨48, true, (513453/1000000)⟩, ⟨49, true, (414071/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨125, true, (121031/250000)⟩, ⟨239, true, (125943/250000)⟩, ⟨235, true, (232673/500000)⟩, ⟨789, false, (308527/1000000)⟩, ⟨59, true, (203377/500000)⟩, ⟨15, true, (34209/100000)⟩, ⟨48, true, (513453/1000000)⟩, ⟨49, true, (414071/1000000)⟩, ⟨369, false, (537903/1000000)⟩, ⟨35, true, (78481/125000)⟩, ⟨347, true, (7293/50000)⟩, ⟨367, true, (56839/500000)⟩, ⟨256, true, (117517/500000)⟩, ⟨479, true, (205171/1000000)⟩, ⟨47, true, (168653/1000000)⟩, ⟨147, true, (246029/1000000)⟩, ⟨78, true, (181937/1000000)⟩, ⟨357, true, (148783/1000000)⟩, ⟨279, true, (113833/500000)⟩, ⟨156, true, (15609/100000)⟩, ⟨257, true, (133457/1000000)⟩, ⟨489, true, (184951/1000000)⟩, ⟨46, true, (979/10000)⟩, ⟨679, true, (44153/250000)⟩, ⟨179, true, (184833/1000000)⟩, ⟨589, true, (82631/500000)⟩, ⟨278, true, (163791/1000000)⟩, ⟨789, true, (149617/1000000)⟩, ⟨569, true, (110377/500000)⟩, ⟨389, true, (118793/1000000)⟩, ⟨38, true, (20969/200000)⟩, ⟨36, true, (199619/1000000)⟩, ⟨25, true, (1271/5000)⟩, ⟨568, true, (465443/1000000)⟩, ⟨468, true, (10053/25000)⟩, ⟨127, true, (173701/500000)⟩, ⟨79, false, (511549/1000000)⟩, ⟨37, false, (351491/1000000)⟩, ⟨39, true, (365229/500000)⟩, ⟨237, true, (91553/500000)⟩, ⟨37, true, (225973/1000000)⟩, ⟨27, true, (16459/125000)⟩, ⟨79, true, (386031/1000000)⟩, ⟨67, true, (55513/500000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 37, 38, 39, 41, 47, 48, 50, 51, 53, 55, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 44, [67, 65, 24], ⟨139, true, (370833/1000000)⟩⟩, ⟨.polynomial 45, [12, 66, 24], ⟨369, true, (38329/100000)⟩⟩, ⟨.polynomial 80, [61, 25, 29], ⟨689, true, (419229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [59, 1, 84, 34, 33, 53], ⟨68, false, (3621/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [60, 2, 85, 35, 89, 78, 66], ⟨456, true, (133923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [61, 3, 86, 36, 12, 76], ⟨469, true, (111653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [62, 71, 48, 46, 91, 80, 68], ⟨457, true, (116279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [63, 72, 49, 47, 13, 79, 28], ⟨478, true, (165099/1000000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (165099/1000000)⟩, ⟨457, true, (116279/1000000)⟩, ⟨469, true, (111653/500000)⟩, ⟨456, true, (133923/1000000)⟩, ⟨68, false, (3621/10000)⟩, ⟨689, true, (419229/1000000)⟩, ⟨369, true, (38329/100000)⟩, ⟨139, true, (370833/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 27, 91, 92, 49, 28, 43], ⟨267, true, (81161/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [62, 28, 92, 93, 23, 2, 24], ⟨467, true, (36737/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [61, 38, 91, 94, 98, 12, 11], ⟨236, true, (4067/20000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [47, 34, 92, 54, 48, 76], ⟨367, false, (95559/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [48, 35, 93, 55, 62, 15], ⟨689, false, (145751/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [62, 23, 90, 52, 45, 22, 98], ⟨57, true, (255849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [63, 24, 91, 53, 14, 84, 78], ⟨157, true, (260437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [63, 32, 35, 54, 102, 46, 99], ⟨67, true, (13987/125000)⟩⟩]
def state70 : List Endpoint := [⟨67, true, (13987/125000)⟩, ⟨157, true, (260437/1000000)⟩, ⟨57, true, (255849/1000000)⟩, ⟨689, false, (145751/250000)⟩, ⟨367, false, (95559/500000)⟩, ⟨236, true, (4067/20000)⟩, ⟨467, true, (36737/250000)⟩, ⟨267, true, (81161/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [64, 33, 36, 55, 102, 54, 20], ⟨79, true, (390081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [63, 9, 43, 94, 29, 12, 50], ⟨567, true, (205931/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [26, 41, 83, 29, 106, 105, 104], ⟨27, true, (33077/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [27, 42, 84, 30, 91, 53, 40], ⟨478, true, (165877/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 43, 85, 31, 89, 53, 45], ⟨578, true, (21583/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 48, 44, 80, 52, 51, 59], ⟨37, true, (228963/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [9, 49, 45, 81, 106, 74, 26], ⟨57, false, (42299/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 50, 46, 82, 12, 103, 24], ⟨237, true, (37369/200000)⟩⟩]
def state71 : List Endpoint := [⟨237, true, (37369/200000)⟩, ⟨57, false, (42299/100000)⟩, ⟨37, true, (228963/1000000)⟩, ⟨578, true, (21583/125000)⟩, ⟨478, true, (165877/1000000)⟩, ⟨27, true, (33077/250000)⟩, ⟨567, true, (205931/1000000)⟩, ⟨79, true, (390081/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨237, true, (37369/200000)⟩, ⟨57, false, (42299/100000)⟩, ⟨37, true, (228963/1000000)⟩, ⟨578, true, (21583/125000)⟩, ⟨478, true, (165877/1000000)⟩, ⟨27, true, (33077/250000)⟩, ⟨567, true, (205931/1000000)⟩, ⟨79, true, (390081/1000000)⟩, ⟨67, true, (13987/125000)⟩, ⟨157, true, (260437/1000000)⟩, ⟨57, true, (255849/1000000)⟩, ⟨367, false, (95559/500000)⟩, ⟨467, true, (36737/250000)⟩, ⟨267, true, (81161/500000)⟩, ⟨457, true, (116279/1000000)⟩, ⟨469, true, (111653/500000)⟩, ⟨68, false, (3621/10000)⟩, ⟨689, true, (419229/1000000)⟩, ⟨369, true, (38329/100000)⟩, ⟨139, true, (370833/1000000)⟩, ⟨59, true, (203377/500000)⟩, ⟨15, true, (34209/100000)⟩, ⟨369, false, (537903/1000000)⟩, ⟨347, true, (7293/50000)⟩, ⟨367, true, (56839/500000)⟩, ⟨479, true, (205171/1000000)⟩, ⟨47, true, (168653/1000000)⟩, ⟨78, true, (181937/1000000)⟩, ⟨357, true, (148783/1000000)⟩, ⟨279, true, (113833/500000)⟩, ⟨489, true, (184951/1000000)⟩, ⟨46, true, (979/10000)⟩, ⟨789, true, (149617/1000000)⟩, ⟨389, true, (118793/1000000)⟩, ⟨38, true, (20969/200000)⟩, ⟨236, false, (47399/100000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 22, 23, 28, 29, 32, 34, 35, 37, 38, 40, 41, 42, 45, 46, 51, 53, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 48, [8, 24], ⟨39, true, (91553/125000)⟩⟩, ⟨.polynomial 50, [3, 27, 24], ⟨34, true, (135869/250000)⟩⟩, ⟨.polynomial 51, [4, 12, 30], ⟨35, true, (126719/200000)⟩⟩, ⟨.polynomial 83, [50, 10, 59], ⟨37, false, (347441/1000000)⟩⟩, ⟨.polynomial 83, [51, 6, 60], ⟨79, false, (508559/1000000)⟩⟩, ⟨.polynomial 52, [31, 32, 9], ⟨48, true, (516467/1000000)⟩⟩, ⟨.polynomial 53, [37, 78, 21], ⟨49, true, (207103/500000)⟩⟩, ⟨.polynomial 54, [17, 34, 10], ⟨58, true, (12209/20000)⟩⟩]
def state72 : List Endpoint := [⟨58, true, (12209/20000)⟩, ⟨49, true, (207103/500000)⟩, ⟨48, true, (516467/1000000)⟩, ⟨79, false, (508559/1000000)⟩, ⟨37, false, (347441/1000000)⟩, ⟨35, true, (126719/200000)⟩, ⟨34, true, (135869/250000)⟩, ⟨39, true, (91553/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 106, [35, 15, 40], ⟨89, true, (144327/200000)⟩⟩, ⟨.polynomial 56, [9, 38, 65], ⟨239, true, (507511/1000000)⟩⟩, ⟨.polynomial 57, [77, 23, 61], ⟨127, true, (174161/500000)⟩⟩, ⟨.polynomial 58, [39, 35, 17], ⟨356, true, (58549/125000)⟩⟩, ⟨.polynomial 60, [24, 16, 62], ⟨468, true, (16233/40000)⟩⟩, ⟨.polynomial 61, [19, 16, 63], ⟨568, true, (94319/200000)⟩⟩, ⟨.polynomial 1, [93, 34, 91, 11, 61], ⟨25, true, (258393/1000000)⟩⟩, ⟨.polynomial 2, [94, 6, 92, 49, 62], ⟨28, true, (29007/250000)⟩⟩]
def state73 : List Endpoint := [⟨28, true, (29007/250000)⟩, ⟨25, true, (258393/1000000)⟩, ⟨568, true, (94319/200000)⟩, ⟨468, true, (16233/40000)⟩, ⟨356, true, (58549/125000)⟩, ⟨127, true, (174161/500000)⟩, ⟨239, true, (507511/1000000)⟩, ⟨89, true, (144327/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 85, [18, 88, 15, 24, 11], ⟨36, true, (101511/500000)⟩⟩, ⟨.polynomial 102, [25, 8, 89, 44, 12], ⟨68, true, (12003/62500)⟩⟩, ⟨.polynomial 6, [97, 51, 17, 89, 56], ⟨38, true, (26283/250000)⟩⟩, ⟨.polynomial 7, [0, 81, 18, 82, 68], ⟨389, true, (59557/500000)⟩⟩, ⟨.polynomial 86, [95, 37, 92, 6, 36], ⟨569, true, (114397/500000)⟩⟩, ⟨.polynomial 87, [48, 77, 28, 78, 17], ⟨789, true, (19139/125000)⟩⟩, ⟨.polynomial 101, [22, 72, 35, 79, 33], ⟨278, true, (42477/250000)⟩⟩, ⟨.polynomial 14, [22, 76, 43, 85, 68], ⟨359, true, (28003/125000)⟩⟩]
def state74 : List Endpoint := [⟨359, true, (28003/125000)⟩, ⟨278, true, (42477/250000)⟩, ⟨789, true, (19139/125000)⟩, ⟨569, true, (114397/500000)⟩, ⟨389, true, (59557/500000)⟩, ⟨38, true, (26283/250000)⟩, ⟨68, true, (12003/62500)⟩, ⟨36, true, (101511/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 17, [44, 54, 15, 77, 69], ⟨589, true, (172257/1000000)⟩⟩, ⟨.polynomial 107, [83, 45, 81, 46, 44, 35, 73], ⟨179, true, (93851/500000)⟩⟩, ⟨.polynomial 67, [76, 46, 4, 101, 43, 36, 69], ⟨679, true, (181777/1000000)⟩⟩, ⟨.polynomial 95, [92, 101, 82, 10, 91, 102, 63], ⟨46, true, (98379/1000000)⟩⟩, ⟨.polynomial 96, [82, 35, 3, 54, 81, 55, 29], ⟨489, true, (194447/1000000)⟩⟩, ⟨.polynomial 97, [99, 56, 43, 13, 97, 21, 75], ⟨257, true, (67637/500000)⟩⟩, ⟨.polynomial 108, [81, 50, 36, 103, 39, 102, 25], ⟨156, true, (159667/1000000)⟩⟩, ⟨.polynomial 98, [7, 36, 51, 31, 30, 1, 79], ⟨279, true, (58391/250000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (58391/250000)⟩, ⟨156, true, (159667/1000000)⟩, ⟨257, true, (67637/500000)⟩, ⟨489, true, (194447/1000000)⟩, ⟨46, true, (98379/1000000)⟩, ⟨679, true, (181777/1000000)⟩, ⟨179, true, (93851/500000)⟩, ⟨589, true, (172257/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [26, 88, 3, 34, 25, 89, 73], ⟨347, true, (149543/1000000)⟩⟩, ⟨.polynomial 73, [25, 89, 8, 35, 53, 90, 74], ⟨357, true, (152927/1000000)⟩⟩, ⟨.polynomial 28, [42, 14, 84, 33, 16, 90, 56], ⟨78, true, (184613/1000000)⟩⟩, ⟨.polynomial 31, [114, 60, 34, 103, 112, 2, 73], ⟨47, true, (171209/1000000)⟩⟩, ⟨.polynomial 75, [12, 0, 56, 3, 35, 50, 84], ⟨479, true, (210323/1000000)⟩⟩, ⟨.polynomial 89, [116, 16, 27, 112, 114, 25, 84], ⟨256, true, (119899/500000)⟩⟩, ⟨.polynomial 32, [19, 11, 18, 46, 37, 88, 79], ⟨367, true, (114723/1000000)⟩⟩, ⟨.polynomial 100, [37, 18, 104, 111, 115, 57, 87], ⟨469, true, (115589/500000)⟩⟩]
def state76 : List Endpoint := [⟨469, true, (115589/500000)⟩, ⟨367, true, (114723/1000000)⟩, ⟨256, true, (119899/500000)⟩, ⟨479, true, (210323/1000000)⟩, ⟨47, true, (171209/1000000)⟩, ⟨78, true, (184613/1000000)⟩, ⟨357, true, (152927/1000000)⟩, ⟨347, true, (149543/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨469, true, (115589/500000)⟩, ⟨367, true, (114723/1000000)⟩, ⟨256, true, (119899/500000)⟩, ⟨479, true, (210323/1000000)⟩, ⟨47, true, (171209/1000000)⟩, ⟨78, true, (184613/1000000)⟩, ⟨357, true, (152927/1000000)⟩, ⟨347, true, (149543/1000000)⟩, ⟨279, true, (58391/250000)⟩, ⟨156, true, (159667/1000000)⟩, ⟨257, true, (67637/500000)⟩, ⟨489, true, (194447/1000000)⟩, ⟨46, true, (98379/1000000)⟩, ⟨679, true, (181777/1000000)⟩, ⟨179, true, (93851/500000)⟩, ⟨589, true, (172257/1000000)⟩, ⟨278, true, (42477/250000)⟩, ⟨789, true, (19139/125000)⟩, ⟨569, true, (114397/500000)⟩, ⟨389, true, (59557/500000)⟩, ⟨38, true, (26283/250000)⟩, ⟨36, true, (101511/500000)⟩, ⟨25, true, (258393/1000000)⟩, ⟨568, true, (94319/200000)⟩, ⟨468, true, (16233/40000)⟩, ⟨127, true, (174161/500000)⟩, ⟨79, false, (508559/1000000)⟩, ⟨37, false, (347441/1000000)⟩, ⟨39, true, (91553/125000)⟩, ⟨237, true, (37369/200000)⟩, ⟨37, true, (228963/1000000)⟩, ⟨478, true, (165877/1000000)⟩, ⟨27, true, (33077/250000)⟩, ⟨79, true, (390081/1000000)⟩, ⟨67, true, (13987/125000)⟩, ⟨57, true, (255849/1000000)⟩, ⟨236, false, (47399/100000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 35, 36, 39, 40, 42, 44, 45, 47, 48, 50, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 79, [30, 35, 6], ⟨35, true, (637739/1000000)⟩⟩, ⟨.polynomial 34, [22, 48, 72], ⟨369, false, (1069/2000)⟩⟩, ⟨.polynomial 35, [14, 73, 2], ⟨49, true, (422557/1000000)⟩⟩, ⟨.polynomial 36, [7, 8, 34], ⟨48, true, (521699/1000000)⟩⟩, ⟨.polynomial 104, [78, 77, 13], ⟨15, true, (345667/1000000)⟩⟩, ⟨.polynomial 37, [79, 76, 23], ⟨59, true, (207397/500000)⟩⟩, ⟨.polynomial 90, [11, 39, 47], ⟨789, false, (301801/1000000)⟩⟩, ⟨.polynomial 41, [36, 17, 13], ⟨235, true, (237523/500000)⟩⟩]
def state77 : List Endpoint := [⟨235, true, (237523/500000)⟩, ⟨789, false, (301801/1000000)⟩, ⟨59, true, (207397/500000)⟩, ⟨15, true, (345667/1000000)⟩, ⟨48, true, (521699/1000000)⟩, ⟨49, true, (422557/1000000)⟩, ⟨369, false, (1069/2000)⟩, ⟨35, true, (637739/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 42, [37, 16, 64], ⟨239, true, (513409/1000000)⟩⟩, ⟨.polynomial 105, [11, 75, 18], ⟨125, true, (98493/200000)⟩⟩, ⟨.polynomial 44, [68, 66, 24], ⟨139, true, (186851/500000)⟩⟩, ⟨.polynomial 45, [12, 67, 24], ⟨369, true, (779/2000)⟩⟩, ⟨.polynomial 80, [62, 25, 29], ⟨689, true, (427889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [60, 1, 84, 34, 33, 54], ⟨68, false, (177757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [61, 2, 85, 35, 89, 78, 67], ⟨456, true, (13453/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [62, 71, 48, 45, 90, 79, 68], ⟨457, true, (29107/250000)⟩⟩]
def state78 : List Endpoint := [⟨457, true, (29107/250000)⟩, ⟨456, true, (13453/100000)⟩, ⟨68, false, (177757/500000)⟩, ⟨689, true, (427889/1000000)⟩, ⟨369, true, (779/2000)⟩, ⟨139, true, (186851/500000)⟩, ⟨125, true, (98493/200000)⟩, ⟨239, true, (513409/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [63, 72, 49, 46, 12, 79, 27], ⟨478, true, (42243/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 26, 90, 91, 49, 27, 42], ⟨267, true, (40791/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 36, 89, 92, 96, 10, 9], ⟨236, true, (103037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [45, 32, 90, 53, 46, 75], ⟨367, false, (186997/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [46, 33, 91, 54, 61, 13], ⟨689, false, (578549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 28, 88, 50, 43, 20, 96], ⟨57, true, (258639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [62, 29, 89, 51, 12, 83, 77], ⟨157, true, (264339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [62, 29, 33, 52, 100, 44, 97], ⟨67, true, (22553/200000)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (22553/200000)⟩, ⟨157, true, (264339/1000000)⟩, ⟨57, true, (258639/1000000)⟩, ⟨689, false, (578549/1000000)⟩, ⟨367, false, (186997/1000000)⟩, ⟨236, true, (103037/500000)⟩, ⟨267, true, (40791/250000)⟩, ⟨478, true, (42243/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [63, 30, 34, 53, 100, 52, 18], ⟨79, true, (394153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [62, 8, 41, 92, 27, 10, 48], ⟨567, true, (208977/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [24, 39, 82, 27, 104, 103, 102], ⟨27, true, (66461/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [25, 40, 83, 28, 90, 51, 38], ⟨478, true, (169203/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [26, 41, 84, 29, 88, 51, 43], ⟨578, true, (43971/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 46, 42, 79, 50, 49, 57], ⟨37, true, (231873/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [9, 47, 43, 80, 104, 73, 24], ⟨57, false, (412349/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 48, 44, 81, 12, 101, 22], ⟨237, true, (23813/125000)⟩⟩]
def state80 : List Endpoint := [⟨237, true, (23813/125000)⟩, ⟨57, false, (412349/1000000)⟩, ⟨37, true, (231873/1000000)⟩, ⟨578, true, (43971/250000)⟩, ⟨478, true, (169203/1000000)⟩, ⟨27, true, (66461/500000)⟩, ⟨567, true, (208977/1000000)⟩, ⟨79, true, (394153/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨237, true, (23813/125000)⟩, ⟨57, false, (412349/1000000)⟩, ⟨37, true, (231873/1000000)⟩, ⟨578, true, (43971/250000)⟩, ⟨478, true, (169203/1000000)⟩, ⟨27, true, (66461/500000)⟩, ⟨567, true, (208977/1000000)⟩, ⟨79, true, (394153/1000000)⟩, ⟨67, true, (22553/200000)⟩, ⟨157, true, (264339/1000000)⟩, ⟨57, true, (258639/1000000)⟩, ⟨367, false, (186997/1000000)⟩, ⟨267, true, (40791/250000)⟩, ⟨457, true, (29107/250000)⟩, ⟨68, false, (177757/500000)⟩, ⟨689, true, (427889/1000000)⟩, ⟨369, true, (779/2000)⟩, ⟨139, true, (186851/500000)⟩, ⟨59, true, (207397/500000)⟩, ⟨15, true, (345667/1000000)⟩, ⟨49, true, (422557/1000000)⟩, ⟨369, false, (1069/2000)⟩, ⟨367, true, (114723/1000000)⟩, ⟨479, true, (210323/1000000)⟩, ⟨47, true, (171209/1000000)⟩, ⟨78, true, (184613/1000000)⟩, ⟨357, true, (152927/1000000)⟩, ⟨347, true, (149543/1000000)⟩, ⟨279, true, (58391/250000)⟩, ⟨489, true, (194447/1000000)⟩, ⟨789, true, (19139/125000)⟩, ⟨389, true, (59557/500000)⟩, ⟨38, true, (26283/250000)⟩, ⟨36, true, (101511/500000)⟩, ⟨236, false, (47399/100000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21, 26, 27, 29, 30, 33, 35, 36, 37, 38, 39, 40, 43, 49, 51, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 48, [8, 22], ⟨39, true, (367169/500000)⟩⟩, ⟨.polynomial 50, [3, 25, 28], ⟨34, true, (4421/8000)⟩⟩, ⟨.polynomial 51, [4, 12, 28], ⟨35, true, (643439/1000000)⟩⟩, ⟨.polynomial 83, [48, 10, 56], ⟨37, false, (343369/1000000)⟩⟩, ⟨.polynomial 83, [49, 6, 57], ⟨79, false, (505649/1000000)⟩⟩, ⟨.polynomial 83, [50, 7, 12], ⟨379, false, (12781/62500)⟩⟩, ⟨.polynomial 52, [30, 31, 10], ⟨48, true, (21001/40000)⟩⟩, ⟨.polynomial 54, [17, 32, 10], ⟨58, true, (9674/15625)⟩⟩]
def state81 : List Endpoint := [⟨58, true, (9674/15625)⟩, ⟨48, true, (21001/40000)⟩, ⟨379, false, (12781/62500)⟩, ⟨79, false, (505649/1000000)⟩, ⟨37, false, (343369/1000000)⟩, ⟨35, true, (643439/1000000)⟩, ⟨34, true, (4421/8000)⟩, ⟨39, true, (367169/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 106, [33, 15, 38], ⟨89, true, (365939/500000)⟩⟩, ⟨.polynomial 56, [9, 37, 62], ⟨239, true, (129267/250000)⟩⟩, ⟨.polynomial 57, [72, 22, 59], ⟨127, true, (87291/250000)⟩⟩, ⟨.polynomial 58, [37, 33, 17], ⟨356, true, (476627/1000000)⟩⟩, ⟨.polynomial 61, [18, 15, 60], ⟨568, true, (477861/1000000)⟩⟩, ⟨.polynomial 1, [87, 31, 85, 10, 58], ⟨25, true, (1313/5000)⟩⟩, ⟨.polynomial 2, [88, 5, 86, 46, 59], ⟨28, true, (117271/1000000)⟩⟩, ⟨.polynomial 109, [13, 85, 48, 86, 61], ⟨46, true, (49501/500000)⟩⟩]
def state82 : List Endpoint := [⟨46, true, (49501/500000)⟩, ⟨28, true, (117271/1000000)⟩, ⟨25, true, (1313/5000)⟩, ⟨568, true, (477861/1000000)⟩, ⟨356, true, (476627/1000000)⟩, ⟨127, true, (87291/250000)⟩, ⟨239, true, (129267/250000)⟩, ⟨89, true, (365939/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 85, [18, 83, 15, 24, 11], ⟨36, true, (206411/1000000)⟩⟩, ⟨.polynomial 102, [25, 8, 84, 42, 12], ⟨68, true, (19717/100000)⟩⟩, ⟨.polynomial 6, [92, 49, 17, 84, 54], ⟨38, true, (1647/15625)⟩⟩, ⟨.polynomial 7, [0, 77, 18, 78, 66], ⟨389, true, (59713/500000)⟩⟩, ⟨.polynomial 86, [90, 35, 87, 7, 34], ⟨569, true, (236937/1000000)⟩⟩, ⟨.polynomial 87, [46, 74, 28, 75, 17], ⟨789, true, (39189/250000)⟩⟩, ⟨.polynomial 101, [22, 70, 34, 76, 33], ⟨278, true, (175891/1000000)⟩⟩, ⟨.polynomial 110, [49, 71, 77, 29, 34], ⟨578, true, (179987/1000000)⟩⟩]
def state83 : List Endpoint := [⟨578, true, (179987/1000000)⟩, ⟨278, true, (175891/1000000)⟩, ⟨789, true, (39189/250000)⟩, ⟨569, true, (236937/1000000)⟩, ⟨389, true, (59713/500000)⟩, ⟨38, true, (1647/15625)⟩, ⟨68, true, (19717/100000)⟩, ⟨36, true, (206411/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 14, [23, 75, 42, 82, 67], ⟨359, true, (113519/500000)⟩⟩, ⟨.polynomial 17, [43, 54, 16, 76, 68], ⟨589, true, (22497/125000)⟩⟩, ⟨.polynomial 107, [81, 44, 79, 45, 43, 36, 72], ⟨179, true, (190961/1000000)⟩⟩, ⟨.polynomial 67, [75, 45, 5, 97, 42, 37, 68], ⟨679, true, (186907/1000000)⟩⟩, ⟨.polynomial 96, [80, 35, 2, 52, 79, 53, 29], ⟨489, true, (205259/1000000)⟩⟩, ⟨.polynomial 97, [94, 54, 42, 14, 92, 21, 73], ⟨257, true, (6859/50000)⟩⟩, ⟨.polynomial 108, [79, 48, 36, 98, 39, 97, 25], ⟨156, true, (163343/1000000)⟩⟩, ⟨.polynomial 98, [6, 36, 49, 31, 30, 1, 77], ⟨279, true, (59879/250000)⟩⟩]
def state84 : List Endpoint := [⟨279, true, (59879/250000)⟩, ⟨156, true, (163343/1000000)⟩, ⟨257, true, (6859/50000)⟩, ⟨489, true, (205259/1000000)⟩, ⟨679, true, (186907/1000000)⟩, ⟨179, true, (190961/1000000)⟩, ⟨589, true, (22497/125000)⟩, ⟨359, true, (113519/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 103, [25, 85, 3, 34, 52, 86, 71], ⟨347, true, (154843/1000000)⟩⟩, ⟨.polynomial 73, [25, 86, 7, 35, 51, 87, 72], ⟨357, true, (39329/250000)⟩⟩, ⟨.polynomial 28, [42, 14, 82, 33, 16, 87, 55], ⟨78, true, (23409/125000)⟩⟩, ⟨.polynomial 31, [109, 58, 34, 98, 107, 2, 71], ⟨47, true, (87023/500000)⟩⟩, ⟨.polynomial 75, [11, 0, 54, 3, 35, 49, 82], ⟨479, true, (107953/500000)⟩⟩, ⟨.polynomial 89, [111, 16, 27, 107, 109, 25, 82], ⟨256, true, (122273/500000)⟩⟩, ⟨.polynomial 32, [19, 10, 18, 46, 37, 86, 77], ⟨367, true, (57879/500000)⟩⟩, ⟨.polynomial 100, [37, 18, 99, 106, 110, 55, 85], ⟨469, true, (47987/200000)⟩⟩]
def state85 : List Endpoint := [⟨469, true, (47987/200000)⟩, ⟨367, true, (57879/500000)⟩, ⟨256, true, (122273/500000)⟩, ⟨479, true, (107953/500000)⟩, ⟨47, true, (87023/500000)⟩, ⟨78, true, (23409/125000)⟩, ⟨357, true, (39329/250000)⟩, ⟨347, true, (154843/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨469, true, (47987/200000)⟩, ⟨367, true, (57879/500000)⟩, ⟨256, true, (122273/500000)⟩, ⟨479, true, (107953/500000)⟩, ⟨47, true, (87023/500000)⟩, ⟨78, true, (23409/125000)⟩, ⟨357, true, (39329/250000)⟩, ⟨347, true, (154843/1000000)⟩, ⟨279, true, (59879/250000)⟩, ⟨156, true, (163343/1000000)⟩, ⟨257, true, (6859/50000)⟩, ⟨489, true, (205259/1000000)⟩, ⟨679, true, (186907/1000000)⟩, ⟨179, true, (190961/1000000)⟩, ⟨589, true, (22497/125000)⟩, ⟨578, true, (179987/1000000)⟩, ⟨278, true, (175891/1000000)⟩, ⟨789, true, (39189/250000)⟩, ⟨569, true, (236937/1000000)⟩, ⟨389, true, (59713/500000)⟩, ⟨38, true, (1647/15625)⟩, ⟨36, true, (206411/1000000)⟩, ⟨46, true, (49501/500000)⟩, ⟨25, true, (1313/5000)⟩, ⟨127, true, (87291/250000)⟩, ⟨379, false, (12781/62500)⟩, ⟨79, false, (505649/1000000)⟩, ⟨37, false, (343369/1000000)⟩, ⟨39, true, (367169/500000)⟩, ⟨237, true, (23813/125000)⟩, ⟨37, true, (231873/1000000)⟩, ⟨478, true, (169203/1000000)⟩, ⟨27, true, (66461/500000)⟩, ⟨567, true, (208977/1000000)⟩, ⟨79, true, (394153/1000000)⟩, ⟨67, true, (22553/200000)⟩, ⟨57, true, (258639/1000000)⟩, ⟨59, true, (207397/500000)⟩, ⟨236, false, (47399/100000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 34, 35, 36, 39, 40, 42, 44, 45, 46, 47, 48, 50, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 79, [30, 36, 6], ⟨35, true, (161957/250000)⟩⟩, ⟨.polynomial 111, [0, 50, 38], ⟨359, true, (2321/10000)⟩⟩, ⟨.polynomial 35, [24, 72, 2], ⟨49, true, (431937/1000000)⟩⟩, ⟨.polynomial 36, [7, 8, 34], ⟨48, true, (530521/1000000)⟩⟩, ⟨.polynomial 37, [76, 74, 22], ⟨59, true, (422937/1000000)⟩⟩, ⟨.polynomial 90, [10, 39, 22], ⟨89, true, (738181/1000000)⟩⟩, ⟨.polynomial 90, [11, 40, 49], ⟨789, false, (29507/100000)⟩⟩, ⟨.polynomial 41, [36, 17, 13], ⟨235, true, (97/200)⟩⟩]
def state86 : List Endpoint := [⟨235, true, (97/200)⟩, ⟨789, false, (29507/100000)⟩, ⟨89, true, (738181/1000000)⟩, ⟨59, true, (422937/1000000)⟩, ⟨48, true, (530521/1000000)⟩, ⟨49, true, (431937/1000000)⟩, ⟨359, true, (2321/10000)⟩, ⟨35, true, (161957/250000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 42, [37, 16, 64], ⟨239, true, (26151/50000)⟩⟩, ⟨.polynomial 44, [67, 65, 22], ⟨139, true, (376961/1000000)⟩⟩, ⟨.polynomial 45, [11, 66, 22], ⟨369, true, (79133/200000)⟩⟩, ⟨.polynomial 112, [44, 26, 62], ⟨568, true, (120491/250000)⟩⟩, ⟨.polynomial 80, [63, 24, 29], ⟨689, true, (436663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [62, 2, 83, 34, 86, 76, 67], ⟨456, true, (67567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [63, 70, 48, 44, 87, 77, 68], ⟨457, true, (58289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [64, 71, 49, 45, 11, 77, 26], ⟨478, true, (86667/500000)⟩⟩]
def state87 : List Endpoint := [⟨478, true, (86667/500000)⟩, ⟨457, true, (58289/500000)⟩, ⟨456, true, (67567/500000)⟩, ⟨689, true, (436663/1000000)⟩, ⟨568, true, (120491/250000)⟩, ⟨369, true, (79133/200000)⟩, ⟨139, true, (376961/1000000)⟩, ⟨239, true, (26151/50000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 25, 87, 88, 48, 26, 40], ⟨267, true, (20499/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [61, 35, 87, 89, 93, 9, 8], ⟨236, true, (208831/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [44, 30, 88, 53, 23, 12], ⟨68, true, (39813/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [45, 31, 89, 54, 46, 75], ⟨367, false, (91451/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,9, true⟩, [46, 32, 90, 55, 69, 45], ⟨369, false, (530167/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [47, 33, 91, 56, 64, 14], ⟨689, false, (574091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [65, 9, 92, 3, 65], ⟨68, false, (21677/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 30, 89, 52, 46, 22, 96], ⟨57, true, (65431/250000)⟩⟩]
def state88 : List Endpoint := [⟨57, true, (65431/250000)⟩, ⟨68, false, (21677/62500)⟩, ⟨689, false, (574091/1000000)⟩, ⟨369, false, (530167/1000000)⟩, ⟨367, false, (91451/500000)⟩, ⟨68, true, (39813/200000)⟩, ⟨236, true, (208831/1000000)⟩, ⟨267, true, (20499/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨57, true, (65431/250000)⟩, ⟨68, false, (21677/62500)⟩, ⟨689, false, (574091/1000000)⟩, ⟨369, false, (530167/1000000)⟩, ⟨367, false, (91451/500000)⟩, ⟨236, true, (208831/1000000)⟩, ⟨267, true, (20499/125000)⟩, ⟨478, true, (86667/500000)⟩, ⟨457, true, (58289/500000)⟩, ⟨456, true, (67567/500000)⟩, ⟨689, true, (436663/1000000)⟩, ⟨568, true, (120491/250000)⟩, ⟨369, true, (79133/200000)⟩, ⟨139, true, (376961/1000000)⟩, ⟨239, true, (26151/50000)⟩, ⟨59, true, (422937/1000000)⟩, ⟨49, true, (431937/1000000)⟩, ⟨359, true, (2321/10000)⟩, ⟨367, true, (57879/500000)⟩, ⟨256, true, (122273/500000)⟩, ⟨479, true, (107953/500000)⟩, ⟨47, true, (87023/500000)⟩, ⟨78, true, (23409/125000)⟩, ⟨357, true, (39329/250000)⟩, ⟨257, true, (6859/50000)⟩, ⟨489, true, (205259/1000000)⟩, ⟨679, true, (186907/1000000)⟩, ⟨589, true, (22497/125000)⟩, ⟨278, true, (175891/1000000)⟩, ⟨789, true, (39189/250000)⟩, ⟨389, true, (59713/500000)⟩, ⟨38, true, (1647/15625)⟩, ⟨36, true, (206411/1000000)⟩, ⟨39, true, (367169/500000)⟩, ⟨237, true, (23813/125000)⟩, ⟨236, false, (47399/100000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 25, 26, 27, 28, 29, 30, 34, 35, 36, 38, 40, 41, 43, 44, 45, 52, 53, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [38, 23, 24, 34, 67, 32, 65], ⟨67, true, (113661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [39, 24, 25, 35, 67, 34, 16], ⟨79, true, (398369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [38, 9, 30, 61, 21, 11, 13], ⟨567, true, (212741/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [6, 29, 54, 21, 71, 70, 69], ⟨27, true, (133611/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [7, 30, 55, 22, 58, 15, 31], ⟨578, true, (180221/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 34, 31, 51, 37, 36, 38], ⟨37, true, (23487/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [8, 35, 32, 52, 71, 47, 21], ⟨57, false, (50159/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 36, 33, 53, 12, 69, 21], ⟨237, true, (12143/62500)⟩⟩]
def state89 : List Endpoint := [⟨237, true, (12143/62500)⟩, ⟨57, false, (50159/125000)⟩, ⟨37, true, (23487/100000)⟩, ⟨578, true, (180221/1000000)⟩, ⟨27, true, (133611/1000000)⟩, ⟨567, true, (212741/1000000)⟩, ⟨79, true, (398369/1000000)⟩, ⟨67, true, (113661/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 48, [7, 26], ⟨39, true, (736269/1000000)⟩⟩, ⟨.polynomial 83, [53, 7, 60], ⟨37, false, (339153/1000000)⟩⟩, ⟨.polynomial 83, [54, 4, 61], ⟨79, false, (125663/250000)⟩⟩, ⟨.polynomial 52, [32, 33, 18], ⟨48, true, (133663/250000)⟩⟩, ⟨.polynomial 54, [12, 34, 7], ⟨58, true, (629217/1000000)⟩⟩, ⟨.polynomial 113, [77, 12, 60], ⟨17, true, (299661/1000000)⟩⟩, ⟨.polynomial 106, [36, 12, 43], ⟨89, true, (742397/1000000)⟩⟩, ⟨.polynomial 57, [73, 21, 62], ⟨127, true, (43749/125000)⟩⟩]
def state90 : List Endpoint := [⟨127, true, (43749/125000)⟩, ⟨89, true, (742397/1000000)⟩, ⟨17, true, (299661/1000000)⟩, ⟨58, true, (629217/1000000)⟩, ⟨48, true, (133663/250000)⟩, ⟨79, false, (125663/250000)⟩, ⟨37, false, (339153/1000000)⟩, ⟨39, true, (736269/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 61, [13, 11, 62], ⟨568, true, (242981/500000)⟩⟩, ⟨.polynomial 2, [85, 2, 83, 48, 61], ⟨28, true, (59271/500000)⟩⟩, ⟨.polynomial 85, [12, 81, 9, 17, 7], ⟨36, true, (104971/500000)⟩⟩, ⟨.polynomial 102, [18, 4, 82, 41, 8], ⟨68, true, (202521/1000000)⟩⟩, ⟨.polynomial 6, [88, 50, 11, 82, 57], ⟨38, true, (21137/200000)⟩⟩, ⟨.polynomial 86, [86, 31, 84, 4, 22], ⟨569, true, (247393/1000000)⟩⟩, ⟨.polynomial 114, [80, 34, 79, 75, 57], ⟨169, true, (95879/1000000)⟩⟩, ⟨.polynomial 87, [45, 74, 21, 75, 13], ⟨789, true, (16059/100000)⟩⟩]
def state91 : List Endpoint := [⟨789, true, (16059/100000)⟩, ⟨169, true, (95879/1000000)⟩, ⟨569, true, (247393/1000000)⟩, ⟨38, true, (21137/200000)⟩, ⟨68, true, (202521/1000000)⟩, ⟨36, true, (104971/500000)⟩, ⟨28, true, (59271/500000)⟩, ⟨568, true, (242981/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 101, [16, 70, 30, 76, 28], ⟨278, true, (91087/500000)⟩⟩, ⟨.polynomial 115, [4, 50, 10, 81, 68], ⟨389, true, (241/2000)⟩⟩, ⟨.polynomial 17, [41, 51, 11, 75, 68], ⟨589, true, (18861/100000)⟩⟩, ⟨.polynomial 67, [73, 42, 3, 92, 37, 27, 68], ⟨679, true, (192303/1000000)⟩⟩, ⟨.polynomial 96, [78, 26, 1, 49, 77, 50, 21], ⟨489, true, (3399/15625)⟩⟩, ⟨.polynomial 97, [90, 51, 37, 11, 88, 16, 72], ⟨257, true, (69629/500000)⟩⟩, ⟨.polynomial 98, [47, 26, 45, 22, 21, 0, 75], ⟨279, true, (24611/100000)⟩⟩, ⟨.polynomial 103, [19, 82, 2, 25, 47, 83, 70], ⟨347, true, (160851/1000000)⟩⟩]
def state92 : List Endpoint := [⟨347, true, (160851/1000000)⟩, ⟨279, true, (24611/100000)⟩, ⟨257, true, (69629/500000)⟩, ⟨489, true, (3399/15625)⟩, ⟨679, true, (192303/1000000)⟩, ⟨589, true, (18861/100000)⟩, ⟨389, true, (241/2000)⟩, ⟨278, true, (91087/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨347, true, (160851/1000000)⟩, ⟨279, true, (24611/100000)⟩, ⟨257, true, (69629/500000)⟩, ⟨489, true, (3399/15625)⟩, ⟨679, true, (192303/1000000)⟩, ⟨589, true, (18861/100000)⟩, ⟨389, true, (241/2000)⟩, ⟨278, true, (91087/500000)⟩, ⟨789, true, (16059/100000)⟩, ⟨169, true, (95879/1000000)⟩, ⟨569, true, (247393/1000000)⟩, ⟨68, true, (202521/1000000)⟩, ⟨36, true, (104971/500000)⟩, ⟨127, true, (43749/125000)⟩, ⟨17, true, (299661/1000000)⟩, ⟨58, true, (629217/1000000)⟩, ⟨79, false, (125663/250000)⟩, ⟨39, true, (736269/1000000)⟩, ⟨237, true, (12143/62500)⟩, ⟨37, true, (23487/100000)⟩, ⟨67, true, (113661/1000000)⟩, ⟨369, false, (530167/1000000)⟩, ⟨478, true, (86667/500000)⟩, ⟨139, true, (376961/1000000)⟩, ⟨59, true, (422937/1000000)⟩, ⟨479, true, (107953/500000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 21, 23, 24, 26, 31, 35, 39, 45, 47, 52, 69, 71, 72, 76, 78, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 73, [15, 33, 5, 19, 24, 34, 27], ⟨357, true, (162179/1000000)⟩⟩, ⟨.polynomial 28, [21, 7, 31, 18, 12, 34, 22], ⟨78, true, (11907/62500)⟩⟩, ⟨.polynomial 29, [43, 35, 15, 38, 42, 25, 28], ⟨147, true, (248009/1000000)⟩⟩, ⟨.polynomial 31, [50, 28, 20, 43, 49, 3, 29], ⟨47, true, (443/2500)⟩⟩, ⟨.polynomial 116, [23, 0, 4], ⟨34, true, (572921/1000000)⟩⟩, ⟨.polynomial 117, [17, 49, 40], ⟨13, true, (197971/500000)⟩⟩, ⟨.polynomial 36, [2, 4, 28], ⟨48, true, (270523/500000)⟩⟩, ⟨.polynomial 37, [52, 50, 17], ⟨59, true, (433393/1000000)⟩⟩]
def state93 : List Endpoint := [⟨59, true, (433393/1000000)⟩, ⟨48, true, (270523/500000)⟩, ⟨13, true, (197971/500000)⟩, ⟨34, true, (572921/1000000)⟩, ⟨47, true, (443/2500)⟩, ⟨147, true, (248009/1000000)⟩, ⟨78, true, (11907/62500)⟩, ⟨357, true, (162179/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 39, [28, 51, 12], ⟨79, true, (99741/250000)⟩⟩, ⟨.polynomial 90, [7, 0, 17], ⟨89, true, (375033/500000)⟩⟩, ⟨.polynomial 90, [8, 1, 37], ⟨789, false, (287019/1000000)⟩⟩, ⟨.polynomial 91, [29, 51, 11], ⟨234, true, (448139/1000000)⟩⟩, ⟨.polynomial 41, [30, 14, 11], ⟨235, true, (19829/40000)⟩⟩, ⟨.polynomial 42, [31, 14, 46], ⟨239, true, (266699/500000)⟩⟩, ⟨.polynomial 118, [54, 21, 36], ⟨248, true, (112127/250000)⟩⟩, ⟨.polynomial 119, [54, 53, 24], ⟨129, true, (281879/1000000)⟩⟩]
def state94 : List Endpoint := [⟨129, true, (281879/1000000)⟩, ⟨248, true, (112127/250000)⟩, ⟨239, true, (266699/500000)⟩, ⟨235, true, (19829/40000)⟩, ⟨234, true, (448139/1000000)⟩, ⟨789, false, (287019/1000000)⟩, ⟨89, true, (375033/500000)⟩, ⟨79, true, (99741/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 94, [4], ⟨123, true, (448139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [46, 50, 8, 36, 10, 54, 20], ⟨478, true, (178389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [46, 28, 61, 63, 65, 5, 4], ⟨236, true, (42361/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [35, 23, 62, 39, 46, 8], ⟨689, false, (113847/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [0, 28, 24, 50, 1, 62, 6], ⟨237, true, (198467/1000000)⟩⟩]
def state95 : List Endpoint := [⟨237, true, (198467/1000000)⟩, ⟨689, false, (113847/200000)⟩, ⟨236, true, (42361/200000)⟩, ⟨478, true, (178389/1000000)⟩, ⟨123, true, (448139/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-572921/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-736269/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197971/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-270523/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-375033/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-433393/1000000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-448139/1000000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-266699/500000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-448139/1000000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-281879/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-247393/1000000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-198467/1000000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-178389/1000000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-299661/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-248009/1000000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-11907/62500),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-443/2500),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-162179/1000000),[])]
def factor28 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-112127/250000),[])]
def factor41 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (572921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((572921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (736269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((736269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (197971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (270523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((270523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (375033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((375033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (433393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((433393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (448139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((448139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (266699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((266699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (448139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((448139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (281879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((281879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (247393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((247393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (198467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((198467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (178389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((178389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (299661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((299661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (248009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((248009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (11907/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((11907/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (443/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((443/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (162179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((162179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (112127/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((112127/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((127021/1000000),(138997/500000)), ((8669/40000),(169631/500000)), ((787811/1000000),(869229/1000000)), ((178597/250000),(852947/1000000)), ((736687/1000000),(43633/50000)), ((341603/500000),(424683/500000)), ((82023/500000),(136947/500000)), ((5901/15625),(149823/250000)), ((108897/200000),(25129/40000)), ((342757/1000000),(230997/500000)), ((233029/250000),1), ((70891/500000),(280341/1000000)), ((255271/1000000),(23513/62500)), ((11439/12500),1)]

def box0 : Box := [((31/251),(188359/500000)), ((31/251),(470329/1000000)), ((2403/3125),(220/251)), ((664551/1000000),(220/251)), ((529671/1000000),(220/251)), ((575239/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((855757/1000000),1), ((31/251),(335449/1000000)), ((31/251),(100853/200000)), ((446233/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(588063/1000000)⟩, ⟨1,0,false,(188359/500000)⟩, ⟨1,2,true,(2403/3125)⟩, ⟨1,13,true,(446233/500000)⟩, ⟨2,5,true,(575239/1000000)⟩, ⟨3,3,true,(664551/1000000)⟩, ⟨3,11,false,(335449/1000000)⟩, ⟨4,10,true,(855757/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(188359/500000)), ((31/251),(343097/1000000)), ((2403/3125),(220/251)), ((664551/1000000),(874707/1000000)), ((617967/1000000),(220/251)), ((595147/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((45381/50000),1), ((31/251),(335449/1000000)), ((48047/200000),(382033/1000000)), ((446233/500000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(617967/1000000)⟩, ⟨5,12,false,(382033/1000000)⟩, ⟨6,1,false,(365209/1000000)⟩, ⟨7,1,false,(343097/1000000)⟩, ⟨8,5,true,(595147/1000000)⟩, ⟨9,12,true,(48047/200000)⟩, ⟨10,10,true,(45381/50000)⟩, ⟨11,3,false,(874707/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(188359/500000)), ((31/251),(343097/1000000)), ((2403/3125),(220/251)), ((664551/1000000),(874707/1000000)), ((38917/62500),(220/251)), ((595147/1000000),(426917/500000)), ((6367/50000),(405087/1000000)), ((88279/250000),(76397/125000)), ((41031/100000),(762529/1000000)), ((65893/250000),(161721/250000)), ((45381/50000),1), ((31/251),(335449/1000000)), ((48047/200000),(382033/1000000)), ((446233/500000),1)]
def cutGroup2 : List Cut := [⟨12,5,false,(426917/500000)⟩, ⟨13,4,true,(38917/62500)⟩, ⟨13,7,false,(76397/125000)⟩, ⟨14,6,true,(6367/50000)⟩, ⟨15,6,false,(405087/1000000)⟩, ⟨16,9,true,(65893/250000)⟩, ⟨17,8,false,(762529/1000000)⟩, ⟨18,8,true,(41031/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(188359/500000)), ((31/251),(343097/1000000)), ((2403/3125),(220/251)), ((664551/1000000),(874707/1000000)), ((38917/62500),(220/251)), ((595147/1000000),(426917/500000)), ((137093/1000000),(190783/500000)), ((7139/20000),(76397/125000)), ((108897/200000),(762529/1000000)), ((314017/1000000),(16613/31250)), ((45381/50000),1), ((31/251),(335449/1000000)), ((48047/200000),(382033/1000000)), ((446233/500000),1)]
def cutGroup3 : List Cut := [⟨19,9,false,(310871/500000)⟩, ⟨20,9,true,(314017/1000000)⟩, ⟨21,6,false,(190783/500000)⟩, ⟨21,7,true,(7139/20000)⟩, ⟨22,9,false,(2317/4000)⟩, ⟨23,6,true,(137093/1000000)⟩, ⟨24,8,true,(108897/200000)⟩, ⟨24,9,false,(16613/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(188359/500000)), ((31/251),(343097/1000000)), ((2403/3125),(43633/50000)), ((664551/1000000),(426917/500000)), ((38917/62500),(220/251)), ((664551/1000000),(426917/500000)), ((7201/50000),(136947/500000)), ((7139/20000),(76397/125000)), ((108897/200000),(25129/40000)), ((314017/1000000),(483373/1000000)), ((45381/50000),1), ((31/251),(335449/1000000)), ((48047/200000),(382033/1000000)), ((446233/500000),1)]
def cutGroup4 : List Cut := [⟨25,6,true,(7201/50000)⟩, ⟨26,6,false,(136947/500000)⟩, ⟨27,8,false,(178579/250000)⟩, ⟨28,8,false,(25129/40000)⟩, ⟨28,9,false,(483373/1000000)⟩, ⟨29,3,false,(426917/500000)⟩, ⟨29,5,true,(664551/1000000)⟩, ⟨30,2,false,(43633/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((127021/1000000),(188359/500000)), ((8669/40000),(343097/1000000)), ((2403/3125),(43633/50000)), ((664551/1000000),(852947/1000000)), ((664551/1000000),(43633/50000)), ((664551/1000000),(852947/1000000)), ((7201/50000),(136947/500000)), ((7139/20000),(76397/125000)), ((108897/200000),(25129/40000)), ((314017/1000000),(483373/1000000)), ((45381/50000),1), ((31/251),(335449/1000000)), ((48047/200000),(382033/1000000)), ((446233/500000),1)]
def cutGroup5 : List Cut := [⟨31,4,false,(43633/50000)⟩, ⟨32,3,false,(852947/1000000)⟩, ⟨33,5,false,(852947/1000000)⟩, ⟨34,1,true,(63747/500000)⟩, ⟨35,4,true,(664551/1000000)⟩, ⟨36,1,true,(70249/500000)⟩, ⟨37,0,true,(127021/1000000)⟩, ⟨38,1,true,(8669/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127021/1000000),(138997/500000)), ((8669/40000),(343097/1000000)), ((787811/1000000),(43633/50000)), ((341603/500000),(852947/1000000)), ((736687/1000000),(43633/50000)), ((664551/1000000),(852947/1000000)), ((7201/50000),(136947/500000)), ((7139/20000),(76397/125000)), ((108897/200000),(25129/40000)), ((314017/1000000),(483373/1000000)), ((45381/50000),1), ((70891/500000),(311901/1000000)), ((48047/200000),(23513/62500)), ((11439/12500),1)]
def cutGroup6 : List Cut := [⟨1,0,false,(138997/500000)⟩, ⟨1,2,true,(787811/1000000)⟩, ⟨1,13,true,(11439/12500)⟩, ⟨3,11,false,(311901/1000000)⟩, ⟨5,4,true,(736687/1000000)⟩, ⟨5,12,false,(23513/62500)⟩, ⟨39,11,true,(70891/500000)⟩, ⟨6,3,true,(341603/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127021/1000000),(138997/500000)), ((8669/40000),(169631/500000)), ((787811/1000000),(869229/1000000)), ((178597/250000),(852947/1000000)), ((736687/1000000),(43633/50000)), ((341603/500000),(424683/500000)), ((7201/50000),(136947/500000)), ((7139/20000),(76397/125000)), ((108897/200000),(25129/40000)), ((314017/1000000),(483373/1000000)), ((233029/250000),1), ((70891/500000),(280341/1000000)), ((255271/1000000),(23513/62500)), ((11439/12500),1)]
def cutGroup7 : List Cut := [⟨7,1,false,(169631/500000)⟩, ⟨8,5,true,(341603/500000)⟩, ⟨40,3,true,(178597/250000)⟩, ⟨40,11,false,(280341/1000000)⟩, ⟨9,12,true,(255271/1000000)⟩, ⟨10,2,false,(869229/1000000)⟩, ⟨10,10,true,(233029/250000)⟩, ⟨12,5,false,(424683/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨13,7,false,(149823/250000)⟩, ⟨20,9,true,(32557/100000)⟩, ⟨41,9,true,(342757/1000000)⟩, ⟨21,7,true,(5901/15625)⟩, ⟨22,9,false,(230997/500000)⟩, ⟨23,6,true,(82023/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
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
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_false p hbox hs hstate95


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmpm
