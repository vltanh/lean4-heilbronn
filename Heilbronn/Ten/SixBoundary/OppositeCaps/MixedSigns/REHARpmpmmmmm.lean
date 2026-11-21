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

/-! The scalar contradiction of the HA/RE route Rpmpmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmmm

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

def facts : List SFact := [Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (1,7,8) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb21 := (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (1,7,8) false) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩]) ht18 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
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
    cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((49064331/125500000))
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,3,7) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1778931/3137500))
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
    cap_seed hs (0,2,9) true (15191399459/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((15191399459/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,7,8⟩
def clause : Clause := [[(-1,[35, 378]), (1,[37, 358]), (-1,[38, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(1,[357, 148]), (-1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [[(-1,[234, 578]), (-1,[347, 258]), (-1,[247, 358]), (1,[237, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 2 3 4 5
def clause : Clause := [[(-1,[234, 578]), (1,[345, 278]), (-1,[245, 378]), (-1,[235, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 7 0 2 3 9
def clause : Clause := [[(-1,[23, 479]), (1,[239, 47]), (-1,[39, 247]), (-1,[29, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 46, 38], ⟨237, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [67, 55, 62, 60, 18], ⟨25, true, (26147/125000)⟩⟩, ⟨.polynomial 2, [61, 34, 60, 36, 20], ⟨358, true, (102133/1000000)⟩⟩, ⟨.polynomial 3, [53, 38, 52, 43, 6], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 4, [53, 41, 52, 43, 15], ⟨138, true, (114571/1000000)⟩⟩, ⟨.polynomial 5, [52, 43, 51, 44, 16], ⟨147, true, (76277/500000)⟩⟩, ⟨.polynomial 6, [53, 34, 51, 36, 7], ⟨245, true, (124507/500000)⟩⟩, ⟨.polynomial 7, [66, 34, 61, 47, 23], ⟨359, true, (9609/50000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (9609/50000)⟩, ⟨245, true, (124507/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨138, true, (114571/1000000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨25, true, (26147/125000)⟩, ⟨237, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 41, 51, 47, 17], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 9, [53, 42, 52, 44, 18], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 10, [59, 34, 52, 45, 16], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 11, [58, 35, 53, 41, 17], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 12, [41, 70, 35, 72, 38, 71, 14], ⟨37, true, (114339/500000)⟩⟩, ⟨.polynomial 13, [9, 66, 48, 76, 62, 68, 19], ⟨36, true, (119983/1000000)⟩⟩, ⟨.polynomial 14, [7, 67, 44, 77, 61, 69, 20], ⟨46, true, (103663/1000000)⟩⟩, ⟨.polynomial 15, [13, 48, 70, 64, 78, 50, 34], ⟨256, true, (71713/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (71713/500000)⟩, ⟨46, true, (103663/1000000)⟩, ⟨36, true, (119983/1000000)⟩, ⟨37, true, (114339/500000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨139, true, (210237/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 5, 67, 55, 72, 49, 35], ⟨469, true, (18449/125000)⟩⟩, ⟨.polynomial 17, [72, 6, 68, 52, 71, 50, 36], ⟨569, true, (5743/40000)⟩⟩, ⟨.polynomial 18, [11, 13, 46, 67, 63, 53, 21], ⟨258, true, (7249/25000)⟩⟩, ⟨.polynomial 19, [48, 50, 42, 55, 45, 11, 21], ⟨379, true, (27253/200000)⟩⟩, ⟨.polynomial 20, [43, 59, 52, 50, 17, 14, 21], ⟨357, true, (25477/250000)⟩⟩, ⟨.polynomial 21, [87, 50, 80, 67, 19, 59, 31], ⟨47, true, (102739/1000000)⟩⟩, ⟨.polynomial 22, [72, 45, 60, 3, 68, 19, 24], ⟨237, true, (3991/25000)⟩⟩, ⟨.polynomial 23, [83, 46, 80, 55, 82, 49, 27], ⟨78, true, (206153/1000000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (206153/1000000)⟩, ⟨237, true, (3991/25000)⟩, ⟨47, true, (102739/1000000)⟩, ⟨357, true, (25477/250000)⟩, ⟨379, true, (27253/200000)⟩, ⟨258, true, (7249/25000)⟩, ⟨569, true, (5743/40000)⟩, ⟨469, true, (18449/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 47, 17, 56, 20, 50, 28], ⟨278, true, (31061/200000)⟩⟩, ⟨.polynomial 25, [55, 57, 60, 51, 64, 48, 29], ⟨178, true, (234759/1000000)⟩⟩, ⟨.polynomial 26, [13, 4, 64], ⟨34, true, (424417/1000000)⟩⟩, ⟨.polynomial 27, [12, 78, 10], ⟨49, true, (68851/200000)⟩⟩, ⟨.polynomial 28, [83, 79, 10], ⟨59, true, (13183/40000)⟩⟩, ⟨.polynomial 29, [6, 75, 67], ⟨234, true, (8641/25000)⟩⟩, ⟨.polynomial 30, [76, 5, 56], ⟨248, true, (68261/200000)⟩⟩, ⟨.polynomial 31, [15, 74, 21], ⟨125, true, (360821/1000000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (360821/1000000)⟩, ⟨248, true, (68261/200000)⟩, ⟨234, true, (8641/25000)⟩, ⟨59, true, (13183/40000)⟩, ⟨49, true, (68851/200000)⟩, ⟨34, true, (424417/1000000)⟩, ⟨178, true, (234759/1000000)⟩, ⟨278, true, (31061/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 11, 61], ⟨345, true, (71977/250000)⟩⟩, ⟨.polynomial 33, [71, 13, 58], ⟨349, true, (64453/200000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (8641/25000)⟩⟩, ⟨.polynomial 35, [2], ⟨135, false, (178023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 77, 87, 99, 95, 32, 28], ⟨356, true, (33653/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 70, 90, 23, 9, 3, 25], ⟨469, true, (84103/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [53, 29, 91, 23, 104, 8, 3], ⟨236, true, (158983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [53, 65, 15, 17, 105, 9, 87], ⟨237, true, (162167/1000000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (162167/1000000)⟩, ⟨236, true, (158983/1000000)⟩, ⟨469, true, (84103/500000)⟩, ⟨356, true, (33653/125000)⟩, ⟨135, false, (178023/250000)⟩, ⟨123, true, (8641/25000)⟩, ⟨349, true, (64453/200000)⟩, ⟨345, true, (71977/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [52, 30, 93, 95, 105, 33, 87], ⟨246, true, (29639/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [52, 79, 87, 1, 9, 76, 71], ⟨157, true, (214179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 33, 85, 1, 90, 79, 37], ⟨368, true, (19767/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [48, 65, 84, 86, 13, 82, 9], ⟨346, true, (183001/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [49, 66, 85, 87, 90, 38, 69], ⟨467, true, (4163/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [47, 68, 71, 74, 18, 104, 103], ⟨37, true, (275713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [48, 69, 72, 75, 85, 81, 41], ⟨137, true, (313107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [49, 70, 73, 76, 3, 10, 4], ⟨367, true, (202921/1000000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (202921/1000000)⟩, ⟨137, true, (313107/1000000)⟩, ⟨37, true, (275713/1000000)⟩, ⟨467, true, (4163/40000)⟩, ⟨346, true, (183001/500000)⟩, ⟨368, true, (19767/200000)⟩, ⟨157, true, (214179/1000000)⟩, ⟨246, true, (29639/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨367, true, (202921/1000000)⟩, ⟨137, true, (313107/1000000)⟩, ⟨37, true, (275713/1000000)⟩, ⟨467, true, (4163/40000)⟩, ⟨157, true, (214179/1000000)⟩, ⟨236, true, (158983/1000000)⟩, ⟨469, true, (84103/500000)⟩, ⟨135, false, (178023/250000)⟩, ⟨123, true, (8641/25000)⟩, ⟨349, true, (64453/200000)⟩, ⟨345, true, (71977/250000)⟩, ⟨248, true, (68261/200000)⟩, ⟨234, true, (8641/25000)⟩, ⟨59, true, (13183/40000)⟩, ⟨178, true, (234759/1000000)⟩, ⟨47, true, (102739/1000000)⟩, ⟨46, true, (103663/1000000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨359, true, (9609/50000)⟩, ⟨147, true, (76277/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 6, 9, 10, 12, 13, 14, 15, 17, 18, 19, 22, 26, 33, 36, 40, 42, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 89, 90, 91, 94, 95, 96, 99, 100, 101, 103, 106, 107, 109, 110, 111, 112, 114] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [23, 42, 44, 47, 9, 18, 49], ⟨379, true, (171131/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [23, 15, 45, 20, 13, 9, 61], ⟨237, true, (25371/125000)⟩⟩, ⟨.polynomial 36, [4, 17, 56], ⟨34, true, (117863/250000)⟩⟩, ⟨.polynomial 37, [19, 64, 9], ⟨49, true, (364869/1000000)⟩⟩, ⟨.polynomial 0, [2, 62, 58], ⟨234, true, (48621/125000)⟩⟩, ⟨.polynomial 38, [59, 6, 24], ⟨134, true, (558661/1000000)⟩⟩, ⟨.polynomial 39, [60, 6, 9], ⟨346, true, (99999/250000)⟩⟩, ⟨.polynomial 40, [78, 3, 74, 4, 43], ⟨24, true, (199233/1000000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (199233/1000000)⟩, ⟨346, true, (99999/250000)⟩, ⟨134, true, (558661/1000000)⟩, ⟨234, true, (48621/125000)⟩, ⟨49, true, (364869/1000000)⟩, ⟨34, true, (117863/250000)⟩, ⟨237, true, (25371/125000)⟩, ⟨379, true, (171131/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [79, 21, 75, 74, 44], ⟨25, true, (214839/1000000)⟩⟩, ⟨.polynomial 3, [4, 61, 17, 19, 33], ⟨235, true, (34859/100000)⟩⟩, ⟨.polynomial 41, [18, 60, 70, 11, 30], ⟨138, true, (517/4000)⟩⟩, ⟨.polynomial 42, [21, 62, 4, 63, 35], ⟨356, true, (68067/250000)⟩⟩, ⟨.polynomial 5, [71, 66, 70, 6, 43], ⟨147, true, (156019/1000000)⟩⟩, ⟨.polynomial 6, [72, 59, 24, 61, 35], ⟨245, true, (129617/500000)⟩⟩, ⟨.polynomial 7, [80, 59, 27, 24, 49], ⟨359, true, (108977/500000)⟩⟩, ⟨.polynomial 8, [74, 66, 72, 9, 44], ⟨146, true, (156019/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (156019/1000000)⟩, ⟨359, true, (108977/500000)⟩, ⟨245, true, (129617/500000)⟩, ⟨147, true, (156019/1000000)⟩, ⟨356, true, (68067/250000)⟩, ⟨138, true, (517/4000)⟩, ⟨235, true, (34859/100000)⟩, ⟨25, true, (214839/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [24, 33, 72, 10, 43], ⟨139, true, (218619/1000000)⟩⟩, ⟨.polynomial 44, [11, 60, 0, 65, 24], ⟨149, true, (110879/1000000)⟩⟩, ⟨.polynomial 45, [13, 81, 12, 87, 26, 34, 45], ⟨36, true, (70713/500000)⟩⟩, ⟨.polynomial 46, [29, 82, 67, 0, 13, 83, 26], ⟨46, true, (135091/1000000)⟩⟩, ⟨.polynomial 47, [15, 82, 14, 87, 28, 16, 47], ⟨39, true, (45373/125000)⟩⟩, ⟨.polynomial 48, [73, 82, 72, 34, 9, 83, 57], ⟨156, true, (7919/62500)⟩⟩, ⟨.polynomial 49, [19, 79, 15, 92, 2, 30, 49], ⟨36, true, (18217/125000)⟩⟩, ⟨.polynomial 50, [82, 8, 5, 13, 79, 33, 30], ⟨249, true, (334981/1000000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (334981/1000000)⟩, ⟨36, true, (18217/125000)⟩, ⟨156, true, (7919/62500)⟩, ⟨39, true, (45373/125000)⟩, ⟨46, true, (135091/1000000)⟩, ⟨36, true, (70713/500000)⟩, ⟨149, true, (110879/1000000)⟩, ⟨139, true, (218619/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [15, 75, 88, 32, 93, 76, 62], ⟨256, true, (76807/500000)⟩⟩, ⟨.polynomial 17, [89, 8, 86, 77, 38, 76, 63], ⟨569, true, (151883/1000000)⟩⟩, ⟨.polynomial 51, [8, 31, 82, 19, 2, 77, 53], ⟨369, true, (91489/500000)⟩⟩, ⟨.polynomial 21, [98, 74, 93, 85, 18, 81, 57], ⟨47, true, (103439/1000000)⟩⟩, ⟨.polynomial 52, [13, 0, 41, 82, 7, 75, 67], ⟨479, true, (19841/200000)⟩⟩, ⟨.polynomial 53, [23, 71, 18, 76, 82, 33, 51], ⟨357, true, (22283/200000)⟩⟩, ⟨.polynomial 54, [40, 71, 78, 3, 24, 4, 37], ⟨469, true, (94247/500000)⟩⟩, ⟨.polynomial 55, [26, 45, 90, 81, 39, 75, 55], ⟨278, true, (99529/500000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (99529/500000)⟩, ⟨469, true, (94247/500000)⟩, ⟨357, true, (22283/200000)⟩, ⟨479, true, (19841/200000)⟩, ⟨47, true, (103439/1000000)⟩, ⟨369, true, (91489/500000)⟩, ⟨569, true, (151883/1000000)⟩, ⟨256, true, (76807/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [80, 82, 84, 76, 26, 74, 57], ⟨178, true, (239621/1000000)⟩⟩, ⟨.polynomial 26, [35, 5, 87], ⟨34, true, (59019/125000)⟩⟩, ⟨.polynomial 56, [11, 95, 7], ⟨39, true, (210857/500000)⟩⟩, ⟨.polynomial 27, [15, 96, 4], ⟨49, true, (83317/200000)⟩⟩, ⟨.polynomial 28, [100, 97, 10], ⟨59, true, (337883/1000000)⟩⟩, ⟨.polynomial 30, [95, 5, 81], ⟨248, true, (192529/500000)⟩⟩, ⟨.polynomial 31, [13, 95, 16], ⟨125, true, (186659/500000)⟩⟩, ⟨.polynomial 32, [93, 9, 86], ⟨345, true, (59483/200000)⟩⟩]
def state10 : List Endpoint := [⟨345, true, (59483/200000)⟩, ⟨125, true, (186659/500000)⟩, ⟨248, true, (192529/500000)⟩, ⟨59, true, (337883/1000000)⟩, ⟨49, true, (83317/200000)⟩, ⟨39, true, (210857/500000)⟩, ⟨34, true, (59019/125000)⟩, ⟨178, true, (239621/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨345, true, (59483/200000)⟩, ⟨125, true, (186659/500000)⟩, ⟨248, true, (192529/500000)⟩, ⟨59, true, (337883/1000000)⟩, ⟨49, true, (83317/200000)⟩, ⟨39, true, (210857/500000)⟩, ⟨34, true, (59019/125000)⟩, ⟨178, true, (239621/1000000)⟩, ⟨479, true, (19841/200000)⟩, ⟨47, true, (103439/1000000)⟩, ⟨36, true, (18217/125000)⟩, ⟨156, true, (7919/62500)⟩, ⟨46, true, (135091/1000000)⟩, ⟨149, true, (110879/1000000)⟩, ⟨146, true, (156019/1000000)⟩, ⟨359, true, (108977/500000)⟩, ⟨245, true, (129617/500000)⟩, ⟨147, true, (156019/1000000)⟩, ⟨138, true, (517/4000)⟩, ⟨235, true, (34859/100000)⟩, ⟨24, true, (199233/1000000)⟩, ⟨234, true, (48621/125000)⟩, ⟨237, true, (25371/125000)⟩, ⟨379, true, (171131/1000000)⟩, ⟨137, true, (313107/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 17, 18, 20, 22, 24, 25, 26, 27, 29, 30, 32, 35, 38, 39, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [59, 24, 17], ⟨134, true, (281063/500000)⟩⟩, ⟨.polynomial 33, [60, 24, 9], ⟨349, true, (45417/125000)⟩⟩, ⟨.polynomial 34, [23], ⟨123, true, (48621/125000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (140517/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [49, 64, 70, 78, 75, 23, 19], ⟨356, true, (15129/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [48, 61, 73, 15, 9, 3, 18], ⟨469, true, (18953/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [45, 20, 74, 18, 81, 27, 3], ⟨236, true, (45663/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [44, 18, 75, 76, 27, 23, 71], ⟨246, true, (256911/1000000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (256911/1000000)⟩, ⟨236, true, (45663/250000)⟩, ⟨469, true, (18953/100000)⟩, ⟨356, true, (15129/50000)⟩, ⟨135, false, (140517/200000)⟩, ⟨123, true, (48621/125000)⟩, ⟨349, true, (45417/125000)⟩, ⟨134, true, (281063/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [44, 67, 71, 30, 72, 7], ⟨147, true, (156507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [45, 68, 72, 31, 10, 66, 62], ⟨157, true, (10797/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [44, 66, 72, 3, 74, 9], ⟨146, true, (156507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [45, 67, 73, 4, 12, 68], ⟨156, true, (127241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 1, 74, 4, 77, 70, 30], ⟨368, true, (829/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 59, 73, 75, 34, 12, 11], ⟨346, true, (25317/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [45, 60, 74, 76, 77, 5, 22], ⟨467, true, (26491/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [43, 62, 64, 67, 21, 86, 85], ⟨37, true, (287069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (287069/1000000)⟩, ⟨467, true, (26491/250000)⟩, ⟨346, true, (25317/62500)⟩, ⟨368, true, (829/8000)⟩, ⟨156, true, (127241/1000000)⟩, ⟨146, true, (156507/1000000)⟩, ⟨157, true, (10797/50000)⟩, ⟨147, true, (156507/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [44, 63, 65, 68, 37, 35, 81], ⟨237, true, (44841/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [45, 64, 66, 69, 16, 74, 35], ⟨137, true, (13099/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [46, 65, 67, 70, 4, 13, 5], ⟨367, true, (222661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [47, 66, 68, 71, 17, 34, 73], ⟨379, true, (23379/125000)⟩⟩, ⟨.polynomial 36, [4, 29, 79], ⟨34, true, (120877/250000)⟩⟩, ⟨.polynomial 37, [33, 87, 15], ⟨49, true, (417621/1000000)⟩⟩, ⟨.polynomial 58, [91, 90, 10], ⟨15, true, (313241/1000000)⟩⟩, ⟨.polynomial 0, [6, 86, 82], ⟨234, true, (82041/200000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (82041/200000)⟩, ⟨15, true, (313241/1000000)⟩, ⟨49, true, (417621/1000000)⟩, ⟨34, true, (120877/250000)⟩, ⟨379, true, (23379/125000)⟩, ⟨367, true, (222661/1000000)⟩, ⟨137, true, (13099/40000)⟩, ⟨237, true, (44841/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [83, 6, 15], ⟨134, true, (288491/500000)⟩⟩, ⟨.polynomial 39, [84, 6, 10], ⟨346, true, (3373/8000)⟩⟩, ⟨.polynomial 40, [101, 4, 98, 5, 67], ⟨24, true, (20919/100000)⟩⟩, ⟨.polynomial 1, [102, 30, 99, 98, 68], ⟨25, true, (215769/1000000)⟩⟩, ⟨.polynomial 59, [98, 8, 33, 83, 70], ⟨389, true, (12481/125000)⟩⟩, ⟨.polynomial 3, [5, 86, 26, 29, 58], ⟨235, true, (3039/8000)⟩⟩, ⟨.polynomial 41, [27, 85, 95, 12, 55], ⟨138, true, (14057/100000)⟩⟩, ⟨.polynomial 6, [95, 82, 33, 84, 58], ⟨245, true, (26641/100000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (26641/100000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (3039/8000)⟩, ⟨389, true, (12481/125000)⟩, ⟨25, true, (215769/1000000)⟩, ⟨24, true, (20919/100000)⟩, ⟨346, true, (3373/8000)⟩, ⟨134, true, (288491/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨245, true, (26641/100000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (3039/8000)⟩, ⟨389, true, (12481/125000)⟩, ⟨25, true, (215769/1000000)⟩, ⟨24, true, (20919/100000)⟩, ⟨346, true, (3373/8000)⟩, ⟨134, true, (288491/500000)⟩, ⟨234, true, (82041/200000)⟩, ⟨15, true, (313241/1000000)⟩, ⟨34, true, (120877/250000)⟩, ⟨379, true, (23379/125000)⟩, ⟨137, true, (13099/40000)⟩, ⟨237, true, (44841/200000)⟩, ⟨37, true, (287069/1000000)⟩, ⟨157, true, (10797/50000)⟩, ⟨236, true, (45663/250000)⟩, ⟨356, true, (15129/50000)⟩, ⟨135, false, (140517/200000)⟩, ⟨123, true, (48621/125000)⟩, ⟨345, true, (59483/200000)⟩, ⟨59, true, (337883/1000000)⟩, ⟨39, true, (210857/500000)⟩, ⟨178, true, (239621/1000000)⟩, ⟨46, true, (135091/1000000)⟩, ⟨149, true, (110879/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 22, 25, 27, 28, 29, 32, 35, 37, 39, 44, 45, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 60, [71, 54, 9, 20, 18], ⟨45, true, (225709/1000000)⟩⟩, ⟨.polynomial 7, [72, 52, 22, 21, 42], ⟨359, true, (56607/250000)⟩⟩, ⟨.polynomial 8, [66, 58, 64, 9, 37], ⟨146, true, (158601/1000000)⟩⟩, ⟨.polynomial 43, [22, 28, 64, 10, 36], ⟨139, true, (116433/500000)⟩⟩, ⟨.polynomial 44, [11, 53, 0, 58, 22], ⟨149, true, (117309/1000000)⟩⟩, ⟨.polynomial 45, [13, 73, 12, 79, 24, 29, 38], ⟨36, true, (32939/200000)⟩⟩, ⟨.polynomial 46, [26, 74, 60, 0, 13, 75, 24], ⟨46, true, (144693/1000000)⟩⟩, ⟨.polynomial 61, [9, 74, 64, 79, 26, 28, 49], ⟨125, true, (94679/250000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (94679/250000)⟩, ⟨46, true, (144693/1000000)⟩, ⟨36, true, (32939/200000)⟩, ⟨149, true, (117309/1000000)⟩, ⟨139, true, (116433/500000)⟩, ⟨146, true, (158601/1000000)⟩, ⟨359, true, (56607/250000)⟩, ⟨45, true, (225709/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [65, 74, 64, 29, 25, 75, 50], ⟨156, true, (131029/1000000)⟩⟩, ⟨.polynomial 50, [73, 7, 4, 11, 70, 29, 27], ⟨249, true, (358319/1000000)⟩⟩, ⟨.polynomial 15, [14, 66, 79, 29, 84, 67, 54], ⟨256, true, (3197/20000)⟩⟩, ⟨.polynomial 17, [80, 7, 77, 68, 32, 67, 55], ⟨569, true, (155061/1000000)⟩⟩, ⟨.polynomial 51, [7, 28, 73, 18, 2, 68, 45], ⟨369, true, (98337/500000)⟩⟩, ⟨.polynomial 21, [88, 66, 84, 76, 17, 72, 49], ⟨47, true, (103553/1000000)⟩⟩, ⟨.polynomial 52, [12, 0, 35, 73, 36, 67, 59], ⟨479, true, (107347/1000000)⟩⟩, ⟨.polynomial 62, [72, 78, 7, 74, 34, 68, 51], ⟨147, true, (160233/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (160233/1000000)⟩, ⟨479, true, (107347/1000000)⟩, ⟨47, true, (103553/1000000)⟩, ⟨369, true, (98337/500000)⟩, ⟨569, true, (155061/1000000)⟩, ⟨256, true, (3197/20000)⟩, ⟨249, true, (358319/1000000)⟩, ⟨156, true, (131029/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [23, 64, 17, 69, 74, 31, 44], ⟨357, true, (115293/1000000)⟩⟩, ⟨.polynomial 54, [37, 64, 71, 4, 24, 5, 35], ⟨469, true, (201281/1000000)⟩⟩, ⟨.polynomial 23, [28, 66, 17, 73, 89, 68, 49], ⟨78, true, (24497/100000)⟩⟩, ⟨.polynomial 55, [27, 42, 83, 74, 38, 69, 49], ⟨278, true, (211619/1000000)⟩⟩, ⟨.polynomial 26, [34, 6, 79], ⟨34, true, (241811/500000)⟩⟩, ⟨.polynomial 56, [15, 87, 8], ⟨39, true, (454369/1000000)⟩⟩, ⟨.polynomial 27, [15, 88, 4], ⟨49, true, (219487/500000)⟩⟩, ⟨.polynomial 63, [9, 4, 73], ⟨48, true, (441523/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (441523/1000000)⟩, ⟨49, true, (219487/500000)⟩, ⟨39, true, (454369/1000000)⟩, ⟨34, true, (241811/500000)⟩, ⟨278, true, (211619/1000000)⟩, ⟨78, true, (24497/100000)⟩, ⟨469, true, (201281/1000000)⟩, ⟨357, true, (115293/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [93, 90, 12], ⟨59, true, (341061/1000000)⟩⟩, ⟨.polynomial 30, [88, 5, 75], ⟨248, true, (397619/1000000)⟩⟩, ⟨.polynomial 31, [15, 88, 17], ⟨125, true, (383879/1000000)⟩⟩, ⟨.polynomial 32, [86, 10, 80], ⟨345, true, (301293/1000000)⟩⟩, ⟨.polynomial 57, [87, 40, 12], ⟨134, true, (145177/250000)⟩⟩, ⟨.polynomial 33, [88, 40, 14], ⟨349, true, (387379/1000000)⟩⟩, ⟨.polynomial 34, [38], ⟨123, true, (82041/200000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (698707/1000000)⟩⟩]
def state18 : List Endpoint := [⟨135, false, (698707/1000000)⟩, ⟨123, true, (82041/200000)⟩, ⟨349, true, (387379/1000000)⟩, ⟨134, true, (145177/250000)⟩, ⟨345, true, (301293/1000000)⟩, ⟨125, true, (383879/1000000)⟩, ⟨248, true, (397619/1000000)⟩, ⟨59, true, (341061/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 92, 98, 106, 103, 34, 30], ⟨356, true, (78449/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 30, 101, 26, 108, 41, 2], ⟨236, true, (19313/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 25, 102, 103, 39, 34, 98], ⟨246, true, (265073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [72, 94, 98, 48, 8, 92, 89], ⟨157, true, (54357/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [71, 92, 98, 2, 100, 7], ⟨146, true, (79563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 0, 99, 2, 102, 95, 38], ⟨368, true, (53693/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 85, 98, 100, 46, 9, 8], ⟨346, true, (427577/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [71, 86, 99, 101, 102, 23, 24], ⟨467, true, (108171/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (108171/1000000)⟩, ⟨346, true, (427577/1000000)⟩, ⟨368, true, (53693/500000)⟩, ⟨146, true, (79563/500000)⟩, ⟨157, true, (54357/250000)⟩, ⟨246, true, (265073/1000000)⟩, ⟨236, true, (19313/100000)⟩, ⟨356, true, (78449/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨467, true, (108171/1000000)⟩, ⟨346, true, (427577/1000000)⟩, ⟨368, true, (53693/500000)⟩, ⟨157, true, (54357/250000)⟩, ⟨236, true, (19313/100000)⟩, ⟨356, true, (78449/250000)⟩, ⟨135, false, (698707/1000000)⟩, ⟨123, true, (82041/200000)⟩, ⟨349, true, (387379/1000000)⟩, ⟨134, true, (145177/250000)⟩, ⟨345, true, (301293/1000000)⟩, ⟨248, true, (397619/1000000)⟩, ⟨59, true, (341061/1000000)⟩, ⟨48, true, (441523/1000000)⟩, ⟨49, true, (219487/500000)⟩, ⟨39, true, (454369/1000000)⟩, ⟨34, true, (241811/500000)⟩, ⟨147, true, (160233/1000000)⟩, ⟨479, true, (107347/1000000)⟩, ⟨47, true, (103553/1000000)⟩, ⟨46, true, (144693/1000000)⟩, ⟨149, true, (117309/1000000)⟩, ⟨359, true, (56607/250000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (3039/8000)⟩, ⟨389, true, (12481/125000)⟩, ⟨234, true, (82041/200000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 25, 26, 33, 35, 38, 41, 42, 43, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [30, 48, 50, 53, 16, 71, 70], ⟨37, true, (289797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [31, 49, 51, 54, 27, 25, 66], ⟨237, true, (236699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [32, 50, 52, 55, 11, 59, 25], ⟨137, true, (33783/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [33, 51, 53, 56, 4, 8, 5], ⟨367, true, (116327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [34, 52, 54, 57, 12, 26, 29], ⟨379, true, (198357/1000000)⟩⟩, ⟨.polynomial 36, [4, 24, 64], ⟨34, true, (9727/20000)⟩⟩, ⟨.polynomial 0, [4, 69, 65], ⟨234, true, (422699/1000000)⟩⟩, ⟨.polynomial 38, [66, 4, 24], ⟨134, true, (591063/1000000)⟩⟩]
def state20 : List Endpoint := [⟨134, true, (591063/1000000)⟩, ⟨234, true, (422699/1000000)⟩, ⟨34, true, (9727/20000)⟩, ⟨379, true, (198357/1000000)⟩, ⟨367, true, (116327/500000)⟩, ⟨137, true, (33783/100000)⟩, ⟨237, true, (236699/1000000)⟩, ⟨37, true, (289797/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [67, 4, 8], ⟨346, true, (17353/40000)⟩⟩, ⟨.polynomial 59, [79, 4, 24, 64, 52], ⟨389, true, (53531/500000)⟩⟩, ⟨.polynomial 3, [3, 67, 17, 20, 41], ⟨235, true, (198223/500000)⟩⟩, ⟨.polynomial 41, [18, 66, 76, 8, 38], ⟨138, true, (146769/1000000)⟩⟩, ⟨.polynomial 64, [25, 63, 26, 64, 40], ⟨45, true, (117349/500000)⟩⟩, ⟨.polynomial 6, [77, 65, 24, 67, 42], ⟨245, true, (26847/100000)⟩⟩, ⟨.polynomial 7, [85, 65, 26, 24, 55], ⟨359, true, (229857/1000000)⟩⟩, ⟨.polynomial 43, [22, 36, 76, 7, 49], ⟨139, true, (60761/250000)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (60761/250000)⟩, ⟨359, true, (229857/1000000)⟩, ⟨245, true, (26847/100000)⟩, ⟨45, true, (117349/500000)⟩, ⟨138, true, (146769/1000000)⟩, ⟨235, true, (198223/500000)⟩, ⟨389, true, (53531/500000)⟩, ⟨346, true, (17353/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [8, 65, 0, 70, 22], ⟨149, true, (121633/1000000)⟩⟩, ⟨.polynomial 45, [10, 85, 9, 91, 24, 37, 51], ⟨36, true, (87641/500000)⟩⟩, ⟨.polynomial 46, [28, 86, 72, 0, 10, 87, 24], ⟨46, true, (74879/500000)⟩⟩, ⟨.polynomial 61, [8, 86, 76, 91, 26, 31, 61], ⟨125, true, (390781/1000000)⟩⟩, ⟨.polynomial 65, [12, 86, 76, 34, 11, 87, 62], ⟨146, true, (2049/12500)⟩⟩, ⟨.polynomial 50, [85, 6, 4, 10, 82, 31, 27], ⟨249, true, (46223/125000)⟩⟩, ⟨.polynomial 17, [91, 6, 88, 79, 34, 78, 66], ⟨569, true, (156943/1000000)⟩⟩, ⟨.polynomial 51, [6, 27, 84, 14, 1, 79, 57], ⟨369, true, (204129/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (204129/1000000)⟩, ⟨569, true, (156943/1000000)⟩, ⟨249, true, (46223/125000)⟩, ⟨146, true, (2049/12500)⟩, ⟨125, true, (390781/1000000)⟩, ⟨46, true, (74879/500000)⟩, ⟨36, true, (87641/500000)⟩, ⟨149, true, (121633/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [99, 42, 39, 87, 96, 83, 59], ⟨47, true, (20767/200000)⟩⟩, ⟨.polynomial 52, [10, 0, 37, 84, 40, 78, 70], ⟨479, true, (111629/1000000)⟩⟩, ⟨.polynomial 62, [83, 89, 6, 85, 33, 79, 63], ⟨147, true, (82173/500000)⟩⟩, ⟨.polynomial 53, [19, 75, 15, 80, 85, 30, 56], ⟨357, true, (58991/500000)⟩⟩, ⟨.polynomial 54, [38, 75, 82, 4, 20, 5, 34], ⟨469, true, (208949/1000000)⟩⟩, ⟨.polynomial 23, [23, 77, 16, 84, 100, 79, 61], ⟨78, true, (247309/1000000)⟩⟩, ⟨.polynomial 26, [29, 5, 89], ⟨34, true, (60829/125000)⟩⟩, ⟨.polynomial 56, [13, 97, 7], ⟨39, true, (472411/1000000)⟩⟩]
def state23 : List Endpoint := [⟨39, true, (472411/1000000)⟩, ⟨34, true, (60829/125000)⟩, ⟨78, true, (247309/1000000)⟩, ⟨469, true, (208949/1000000)⟩, ⟨357, true, (58991/500000)⟩, ⟨147, true, (82173/500000)⟩, ⟨479, true, (111629/1000000)⟩, ⟨47, true, (20767/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨39, true, (472411/1000000)⟩, ⟨34, true, (60829/125000)⟩, ⟨78, true, (247309/1000000)⟩, ⟨469, true, (208949/1000000)⟩, ⟨357, true, (58991/500000)⟩, ⟨147, true, (82173/500000)⟩, ⟨479, true, (111629/1000000)⟩, ⟨47, true, (20767/200000)⟩, ⟨569, true, (156943/1000000)⟩, ⟨146, true, (2049/12500)⟩, ⟨125, true, (390781/1000000)⟩, ⟨46, true, (74879/500000)⟩, ⟨149, true, (121633/1000000)⟩, ⟨359, true, (229857/1000000)⟩, ⟨245, true, (26847/100000)⟩, ⟨138, true, (146769/1000000)⟩, ⟨235, true, (198223/500000)⟩, ⟨389, true, (53531/500000)⟩, ⟨234, true, (422699/1000000)⟩, ⟨379, true, (198357/1000000)⟩, ⟨137, true, (33783/100000)⟩, ⟨237, true, (236699/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 17, 18, 20, 21, 22, 25, 27, 29, 30, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [11, 61, 3], ⟨49, true, (451707/1000000)⟩⟩, ⟨.polynomial 63, [8, 3, 46], ⟨48, true, (27759/62500)⟩⟩, ⟨.polynomial 28, [66, 63, 10], ⟨59, true, (342943/1000000)⟩⟩, ⟨.polynomial 32, [57, 7, 51], ⟨345, true, (151991/500000)⟩⟩, ⟨.polynomial 57, [58, 24, 9], ⟨134, true, (74397/125000)⟩⟩, ⟨.polynomial 33, [59, 24, 11], ⟨349, true, (201493/500000)⟩⟩, ⟨.polynomial 34, [24], ⟨123, true, (422699/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (348009/500000)⟩⟩]
def state24 : List Endpoint := [⟨135, false, (348009/500000)⟩, ⟨123, true, (422699/1000000)⟩, ⟨349, true, (201493/500000)⟩, ⟨134, true, (74397/125000)⟩, ⟨345, true, (151991/500000)⟩, ⟨59, true, (342943/1000000)⟩, ⟨48, true, (27759/62500)⟩, ⟨49, true, (451707/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [43, 17, 71, 19, 78, 26, 1], ⟨236, true, (49823/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [42, 63, 67, 30, 19, 61, 58], ⟨157, true, (218401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 61, 67, 1, 24, 6, 59], ⟨456, true, (42341/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [36, 54, 56, 59, 12, 77, 76], ⟨37, true, (290513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [37, 55, 57, 60, 30, 28, 72], ⟨237, true, (243613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [38, 56, 58, 61, 8, 65, 28], ⟨137, true, (172261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [39, 57, 59, 62, 8, 27, 31], ⟨379, true, (206667/1000000)⟩⟩, ⟨.polynomial 36, [3, 22, 69], ⟨34, true, (121837/250000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (121837/250000)⟩, ⟨379, true, (206667/1000000)⟩, ⟨137, true, (172261/500000)⟩, ⟨237, true, (243613/1000000)⟩, ⟨37, true, (290513/1000000)⟩, ⟨456, true, (42341/250000)⟩, ⟨157, true, (218401/1000000)⟩, ⟨236, true, (49823/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [3, 74, 70], ⟨234, true, (429613/1000000)⟩⟩, ⟨.polynomial 38, [71, 3, 22], ⟨134, true, (150467/250000)⟩⟩, ⟨.polynomial 59, [83, 3, 18, 68, 56], ⟨389, true, (22277/200000)⟩⟩, ⟨.polynomial 3, [2, 71, 12, 15, 45], ⟨235, true, (50777/125000)⟩⟩, ⟨.polynomial 41, [13, 70, 80, 6, 42], ⟨138, true, (150533/1000000)⟩⟩, ⟨.polynomial 64, [19, 67, 20, 68, 44], ⟨45, true, (240147/1000000)⟩⟩, ⟨.polynomial 7, [88, 68, 19, 18, 58], ⟨359, true, (232109/1000000)⟩⟩, ⟨.polynomial 43, [16, 35, 79, 5, 52], ⟨139, true, (250241/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (250241/1000000)⟩, ⟨359, true, (232109/1000000)⟩, ⟨45, true, (240147/1000000)⟩, ⟨138, true, (150533/1000000)⟩, ⟨235, true, (50777/125000)⟩, ⟨389, true, (22277/200000)⟩, ⟨134, true, (150467/250000)⟩, ⟨234, true, (429613/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [6, 68, 0, 73, 16], ⟨149, true, (15603/125000)⟩⟩, ⟨.polynomial 45, [8, 88, 7, 94, 18, 36, 54], ⟨36, true, (181667/1000000)⟩⟩, ⟨.polynomial 46, [22, 89, 75, 0, 8, 90, 18], ⟨46, true, (153273/1000000)⟩⟩, ⟨.polynomial 61, [7, 89, 79, 94, 20, 24, 64], ⟨125, true, (99491/250000)⟩⟩, ⟨.polynomial 17, [92, 4, 89, 80, 25, 79, 67], ⟨569, true, (79111/500000)⟩⟩, ⟨.polynomial 67, [18, 5, 0, 11, 75, 80, 21], ⟨469, true, (210137/1000000)⟩⟩, ⟨.polynomial 66, [100, 36, 30, 88, 97, 84, 60], ⟨47, true, (3331/31250)⟩⟩, ⟨.polynomial 52, [8, 0, 28, 85, 31, 79, 71], ⟨479, true, (114739/1000000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (114739/1000000)⟩, ⟨47, true, (3331/31250)⟩, ⟨469, true, (210137/1000000)⟩, ⟨569, true, (79111/500000)⟩, ⟨125, true, (99491/250000)⟩, ⟨46, true, (153273/1000000)⟩, ⟨36, true, (181667/1000000)⟩, ⟨149, true, (15603/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (114739/1000000)⟩, ⟨47, true, (3331/31250)⟩, ⟨469, true, (210137/1000000)⟩, ⟨569, true, (79111/500000)⟩, ⟨125, true, (99491/250000)⟩, ⟨46, true, (153273/1000000)⟩, ⟨36, true, (181667/1000000)⟩, ⟨149, true, (15603/125000)⟩, ⟨359, true, (232109/1000000)⟩, ⟨45, true, (240147/1000000)⟩, ⟨138, true, (150533/1000000)⟩, ⟨235, true, (50777/125000)⟩, ⟨389, true, (22277/200000)⟩, ⟨134, true, (150467/250000)⟩, ⟨234, true, (429613/1000000)⟩, ⟨34, true, (121837/250000)⟩, ⟨379, true, (206667/1000000)⟩, ⟨137, true, (172261/500000)⟩, ⟨237, true, (243613/1000000)⟩, ⟨37, true, (290513/1000000)⟩, ⟨157, true, (218401/1000000)⟩, ⟨135, false, (348009/500000)⟩, ⟨123, true, (422699/1000000)⟩, ⟨345, true, (151991/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 28, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [52, 58, 4, 54, 22, 48, 33], ⟨147, true, (20847/125000)⟩⟩, ⟨.polynomial 53, [14, 44, 11, 49, 54, 21, 27], ⟨357, true, (119901/1000000)⟩⟩, ⟨.polynomial 68, [16, 44, 15, 57, 24, 4, 33], ⟨369, true, (42157/200000)⟩⟩, ⟨.polynomial 54, [26, 45, 52, 0, 16, 6, 24], ⟨469, true, (214839/1000000)⟩⟩, ⟨.polynomial 23, [19, 47, 13, 54, 70, 49, 33], ⟨78, true, (31073/125000)⟩⟩, ⟨.polynomial 26, [24, 6, 59], ⟨34, true, (98021/200000)⟩⟩, ⟨.polynomial 56, [12, 67, 3], ⟨39, true, (121363/250000)⟩⟩, ⟨.polynomial 27, [12, 68, 3], ⟨49, true, (57639/125000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (57639/125000)⟩, ⟨39, true, (121363/250000)⟩, ⟨34, true, (98021/200000)⟩, ⟨78, true, (31073/125000)⟩, ⟨469, true, (214839/1000000)⟩, ⟨369, true, (42157/200000)⟩, ⟨357, true, (119901/1000000)⟩, ⟨147, true, (20847/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [9, 3, 53], ⟨48, true, (28011/62500)⟩⟩, ⟨.polynomial 28, [73, 70, 12], ⟨59, true, (172111/500000)⟩⟩, ⟨.polynomial 32, [64, 8, 58], ⟨345, true, (305901/1000000)⟩⟩, ⟨.polynomial 57, [65, 28, 10], ⟨134, true, (302149/500000)⟩⟩, ⟨.polynomial 33, [66, 28, 12], ⟨349, true, (207203/500000)⟩⟩, ⟨.polynomial 34, [27], ⟨123, true, (429613/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (694099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [49, 69, 73, 33, 19, 67, 64], ⟨157, true, (219413/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (219413/1000000)⟩, ⟨135, false, (694099/1000000)⟩, ⟨123, true, (429613/1000000)⟩, ⟨349, true, (207203/500000)⟩, ⟨134, true, (302149/500000)⟩, ⟨345, true, (305901/1000000)⟩, ⟨59, true, (172111/500000)⟩, ⟨48, true, (28011/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [43, 59, 61, 64, 10, 82, 81], ⟨37, true, (291339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [44, 60, 62, 65, 31, 28, 77], ⟨237, true, (123791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [45, 61, 63, 66, 6, 70, 28], ⟨137, true, (69733/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [46, 62, 64, 67, 6, 27, 31], ⟨379, true, (106093/500000)⟩⟩, ⟨.polynomial 36, [3, 21, 74], ⟨34, true, (490931/1000000)⟩⟩, ⟨.polynomial 0, [3, 79, 75], ⟨234, true, (216791/500000)⟩⟩, ⟨.polynomial 38, [76, 3, 21], ⟨134, true, (608441/1000000)⟩⟩, ⟨.polynomial 59, [88, 3, 16, 73, 61], ⟨389, true, (114429/1000000)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (114429/1000000)⟩, ⟨134, true, (608441/1000000)⟩, ⟨234, true, (216791/500000)⟩, ⟨34, true, (490931/1000000)⟩, ⟨379, true, (106093/500000)⟩, ⟨137, true, (69733/200000)⟩, ⟨237, true, (123791/500000)⟩, ⟨37, true, (291339/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 3, [2, 76, 10, 13, 52], ⟨235, true, (411953/1000000)⟩⟩, ⟨.polynomial 41, [11, 75, 85, 6, 49], ⟨138, true, (152703/1000000)⟩⟩, ⟨.polynomial 64, [17, 72, 18, 73, 51], ⟨45, true, (244451/1000000)⟩⟩, ⟨.polynomial 7, [93, 73, 17, 16, 63], ⟨359, true, (7303/31250)⟩⟩, ⟨.polynomial 43, [14, 35, 84, 5, 59], ⟨139, true, (254857/1000000)⟩⟩, ⟨.polynomial 44, [6, 73, 0, 78, 14], ⟨149, true, (126871/1000000)⟩⟩, ⟨.polynomial 45, [8, 93, 7, 99, 16, 35, 61], ⟨36, true, (18569/100000)⟩⟩, ⟨.polynomial 46, [20, 94, 80, 0, 8, 95, 16], ⟨46, true, (3111/20000)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (3111/20000)⟩, ⟨36, true, (18569/100000)⟩, ⟨149, true, (126871/1000000)⟩, ⟨139, true, (254857/1000000)⟩, ⟨359, true, (7303/31250)⟩, ⟨45, true, (244451/1000000)⟩, ⟨138, true, (152703/1000000)⟩, ⟨235, true, (411953/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨46, true, (3111/20000)⟩, ⟨36, true, (18569/100000)⟩, ⟨149, true, (126871/1000000)⟩, ⟨139, true, (254857/1000000)⟩, ⟨359, true, (7303/31250)⟩, ⟨45, true, (244451/1000000)⟩, ⟨138, true, (152703/1000000)⟩, ⟨235, true, (411953/1000000)⟩, ⟨389, true, (114429/1000000)⟩, ⟨134, true, (608441/1000000)⟩, ⟨234, true, (216791/500000)⟩, ⟨34, true, (490931/1000000)⟩, ⟨379, true, (106093/500000)⟩, ⟨137, true, (69733/200000)⟩, ⟨237, true, (123791/500000)⟩, ⟨37, true, (291339/1000000)⟩, ⟨157, true, (219413/1000000)⟩, ⟨135, false, (694099/1000000)⟩, ⟨123, true, (429613/1000000)⟩, ⟨345, true, (305901/1000000)⟩, ⟨59, true, (172111/500000)⟩, ⟨39, true, (121363/250000)⟩, ⟨469, true, (214839/1000000)⟩, ⟨479, true, (114739/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 28, 32, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [7, 62, 52, 67, 18, 20, 37], ⟨125, true, (402123/1000000)⟩⟩, ⟨.polynomial 17, [65, 4, 62, 53, 21, 52, 40], ⟨569, true, (159053/1000000)⟩⟩, ⟨.polynomial 66, [72, 25, 23, 60, 69, 56, 34], ⟨47, true, (108587/1000000)⟩⟩, ⟨.polynomial 52, [7, 0, 23, 57, 24, 51, 43], ⟨479, true, (14623/125000)⟩⟩, ⟨.polynomial 62, [56, 62, 3, 58, 22, 52, 37], ⟨147, true, (10509/62500)⟩⟩, ⟨.polynomial 53, [14, 48, 11, 53, 58, 21, 31], ⟨357, true, (60553/500000)⟩⟩, ⟨.polynomial 68, [16, 48, 15, 61, 24, 28, 37], ⟨369, true, (107933/500000)⟩⟩, ⟨.polynomial 54, [26, 49, 56, 0, 16, 5, 24], ⟨469, true, (218821/1000000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (218821/1000000)⟩, ⟨369, true, (107933/500000)⟩, ⟨357, true, (60553/500000)⟩, ⟨147, true, (10509/62500)⟩, ⟨479, true, (14623/125000)⟩, ⟨47, true, (108587/1000000)⟩, ⟨569, true, (159053/1000000)⟩, ⟨125, true, (402123/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [19, 51, 13, 58, 74, 53, 37], ⟨78, true, (250143/1000000)⟩⟩, ⟨.polynomial 26, [24, 6, 63], ⟨34, true, (246463/500000)⟩⟩, ⟨.polynomial 56, [11, 71, 3], ⟨39, true, (123639/250000)⟩⟩, ⟨.polynomial 27, [11, 72, 3], ⟨49, true, (467371/1000000)⟩⟩, ⟨.polynomial 63, [9, 3, 57], ⟨48, true, (45173/100000)⟩⟩, ⟨.polynomial 28, [77, 74, 11], ⟨59, true, (345053/1000000)⟩⟩, ⟨.polynomial 32, [68, 8, 62], ⟨345, true, (153553/500000)⟩⟩, ⟨.polynomial 57, [69, 28, 10], ⟨134, true, (609809/1000000)⟩⟩]
def state33 : List Endpoint := [⟨134, true, (609809/1000000)⟩, ⟨345, true, (153553/500000)⟩, ⟨59, true, (345053/1000000)⟩, ⟨48, true, (45173/100000)⟩, ⟨49, true, (467371/1000000)⟩, ⟨39, true, (123639/250000)⟩, ⟨34, true, (246463/500000)⟩, ⟨78, true, (250143/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [70, 28, 12], ⟨349, true, (42217/100000)⟩⟩, ⟨.polynomial 34, [27], ⟨123, true, (216791/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (346447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [53, 73, 77, 33, 18, 71, 68], ⟨157, true, (219999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [47, 63, 65, 68, 10, 86, 85], ⟨37, true, (292011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [48, 64, 66, 69, 31, 28, 81], ⟨237, true, (249891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [49, 65, 67, 70, 6, 74, 28], ⟨137, true, (351113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [50, 66, 68, 71, 6, 27, 31], ⟨379, true, (108003/500000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (108003/500000)⟩, ⟨137, true, (351113/1000000)⟩, ⟨237, true, (249891/1000000)⟩, ⟨37, true, (292011/1000000)⟩, ⟨157, true, (219999/1000000)⟩, ⟨135, false, (346447/500000)⟩, ⟨123, true, (216791/500000)⟩, ⟨349, true, (42217/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [3, 21, 78], ⟨34, true, (246799/500000)⟩⟩, ⟨.polynomial 0, [3, 83, 79], ⟨234, true, (435891/1000000)⟩⟩, ⟨.polynomial 38, [80, 3, 21], ⟨134, true, (612257/1000000)⟩⟩, ⟨.polynomial 59, [92, 3, 16, 77, 65], ⟨389, true, (116549/1000000)⟩⟩, ⟨.polynomial 3, [2, 80, 10, 13, 56], ⟨235, true, (41533/100000)⟩⟩, ⟨.polynomial 41, [11, 79, 89, 6, 53], ⟨138, true, (76981/500000)⟩⟩, ⟨.polynomial 64, [17, 76, 18, 77, 55], ⟨45, true, (247431/1000000)⟩⟩, ⟨.polynomial 7, [97, 77, 17, 16, 67], ⟨359, true, (234709/1000000)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (234709/1000000)⟩, ⟨45, true, (247431/1000000)⟩, ⟨138, true, (76981/500000)⟩, ⟨235, true, (41533/100000)⟩, ⟨389, true, (116549/1000000)⟩, ⟨134, true, (612257/1000000)⟩, ⟨234, true, (435891/1000000)⟩, ⟨34, true, (246799/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨359, true, (234709/1000000)⟩, ⟨45, true, (247431/1000000)⟩, ⟨138, true, (76981/500000)⟩, ⟨235, true, (41533/100000)⟩, ⟨389, true, (116549/1000000)⟩, ⟨134, true, (612257/1000000)⟩, ⟨234, true, (435891/1000000)⟩, ⟨34, true, (246799/500000)⟩, ⟨379, true, (108003/500000)⟩, ⟨137, true, (351113/1000000)⟩, ⟨237, true, (249891/1000000)⟩, ⟨37, true, (292011/1000000)⟩, ⟨157, true, (219999/1000000)⟩, ⟨135, false, (346447/500000)⟩, ⟨123, true, (216791/500000)⟩, ⟨345, true, (153553/500000)⟩, ⟨59, true, (345053/1000000)⟩, ⟨39, true, (123639/250000)⟩, ⟨469, true, (218821/1000000)⟩, ⟨479, true, (14623/125000)⟩, ⟨46, true, (3111/20000)⟩, ⟨149, true, (126871/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 24, 28, 32, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 43, [14, 21, 54, 5, 29], ⟨139, true, (257649/1000000)⟩⟩, ⟨.polynomial 44, [6, 43, 0, 48, 14], ⟨149, true, (128101/1000000)⟩⟩, ⟨.polynomial 45, [8, 63, 7, 69, 16, 22, 31], ⟨36, true, (588/3125)⟩⟩, ⟨.polynomial 46, [18, 64, 50, 0, 8, 65, 16], ⟨46, true, (31387/200000)⟩⟩, ⟨.polynomial 61, [7, 64, 54, 69, 18, 20, 39], ⟨125, true, (20229/50000)⟩⟩, ⟨.polynomial 17, [67, 4, 64, 55, 21, 54, 42], ⟨569, true, (39891/250000)⟩⟩, ⟨.polynomial 66, [74, 25, 23, 62, 71, 58, 36], ⟨47, true, (27497/250000)⟩⟩, ⟨.polynomial 52, [7, 0, 23, 59, 24, 53, 45], ⟨479, true, (118539/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (118539/1000000)⟩, ⟨47, true, (27497/250000)⟩, ⟨569, true, (39891/250000)⟩, ⟨125, true, (20229/50000)⟩, ⟨46, true, (31387/200000)⟩, ⟨36, true, (588/3125)⟩, ⟨149, true, (128101/1000000)⟩, ⟨139, true, (257649/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [58, 64, 3, 60, 22, 54, 39], ⟨147, true, (84469/500000)⟩⟩, ⟨.polynomial 53, [14, 50, 11, 55, 60, 21, 33], ⟨357, true, (24361/200000)⟩⟩, ⟨.polynomial 68, [16, 50, 15, 63, 24, 28, 39], ⟨369, true, (219459/1000000)⟩⟩, ⟨.polynomial 54, [26, 51, 58, 0, 16, 5, 24], ⟨469, true, (221331/1000000)⟩⟩, ⟨.polynomial 23, [19, 53, 13, 60, 76, 55, 39], ⟨78, true, (12563/50000)⟩⟩, ⟨.polynomial 26, [24, 6, 65], ⟨34, true, (494999/1000000)⟩⟩, ⟨.polynomial 56, [11, 73, 3], ⟨39, true, (500619/1000000)⟩⟩, ⟨.polynomial 27, [11, 74, 3], ⟨49, true, (235633/500000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (235633/500000)⟩, ⟨39, true, (500619/1000000)⟩, ⟨34, true, (494999/1000000)⟩, ⟨78, true, (12563/50000)⟩, ⟨469, true, (221331/1000000)⟩, ⟨369, true, (219459/1000000)⟩, ⟨357, true, (24361/200000)⟩, ⟨147, true, (84469/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 63, [9, 3, 59], ⟨48, true, (56781/125000)⟩⟩, ⟨.polynomial 28, [79, 76, 11], ⟨59, true, (86391/250000)⟩⟩, ⟨.polynomial 32, [70, 8, 64], ⟨345, true, (61561/200000)⟩⟩, ⟨.polynomial 57, [71, 28, 10], ⟨134, true, (613051/1000000)⟩⟩, ⟨.polynomial 33, [72, 28, 12], ⟨349, true, (85509/200000)⟩⟩, ⟨.polynomial 34, [27], ⟨123, true, (435891/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (138439/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [55, 75, 79, 33, 18, 73, 70], ⟨157, true, (44069/200000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (44069/200000)⟩, ⟨135, false, (138439/200000)⟩, ⟨123, true, (435891/1000000)⟩, ⟨349, true, (85509/200000)⟩, ⟨134, true, (613051/1000000)⟩, ⟨345, true, (61561/200000)⟩, ⟨59, true, (86391/250000)⟩, ⟨48, true, (56781/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [49, 65, 67, 70, 10, 88, 87], ⟨37, true, (36563/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [50, 66, 68, 71, 31, 28, 83], ⟨237, true, (251243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [51, 67, 69, 72, 6, 76, 28], ⟨137, true, (70509/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [52, 68, 70, 73, 6, 27, 31], ⟨379, true, (218637/1000000)⟩⟩, ⟨.polynomial 36, [3, 21, 80], ⟨34, true, (123873/250000)⟩⟩, ⟨.polynomial 0, [3, 85, 81], ⟨234, true, (437243/1000000)⟩⟩, ⟨.polynomial 38, [82, 3, 21], ⟨134, true, (614483/1000000)⟩⟩, ⟨.polynomial 69, [83, 3, 23], ⟨349, true, (13443/31250)⟩⟩]
def state39 : List Endpoint := [⟨349, true, (13443/31250)⟩, ⟨134, true, (614483/1000000)⟩, ⟨234, true, (437243/1000000)⟩, ⟨34, true, (123873/250000)⟩, ⟨379, true, (218637/1000000)⟩, ⟨137, true, (70509/200000)⟩, ⟨237, true, (251243/1000000)⟩, ⟨37, true, (36563/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨349, true, (13443/31250)⟩, ⟨134, true, (614483/1000000)⟩, ⟨234, true, (437243/1000000)⟩, ⟨34, true, (123873/250000)⟩, ⟨379, true, (218637/1000000)⟩, ⟨137, true, (70509/200000)⟩, ⟨237, true, (251243/1000000)⟩, ⟨37, true, (36563/125000)⟩, ⟨157, true, (44069/200000)⟩, ⟨135, false, (138439/200000)⟩, ⟨123, true, (435891/1000000)⟩, ⟨345, true, (61561/200000)⟩, ⟨59, true, (86391/250000)⟩, ⟨48, true, (56781/125000)⟩, ⟨49, true, (235633/500000)⟩, ⟨39, true, (500619/1000000)⟩, ⟨469, true, (221331/1000000)⟩, ⟨479, true, (118539/1000000)⟩, ⟨46, true, (31387/200000)⟩, ⟨149, true, (128101/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 24, 28, 30, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [61, 4, 15, 46, 34], ⟨389, true, (4719/40000)⟩⟩, ⟨.polynomial 3, [3, 49, 11, 12, 25], ⟨235, true, (417303/1000000)⟩⟩, ⟨.polynomial 41, [12, 48, 58, 7, 22], ⟨138, true, (19337/125000)⟩⟩, ⟨.polynomial 64, [16, 45, 17, 46, 24], ⟨45, true, (249327/1000000)⟩⟩, ⟨.polynomial 43, [14, 23, 56, 5, 31], ⟨139, true, (32413/125000)⟩⟩, ⟨.polynomial 44, [6, 45, 0, 50, 14], ⟨149, true, (5153/40000)⟩⟩, ⟨.polynomial 70, [21, 48, 18, 6, 37], ⟨359, true, (118119/500000)⟩⟩, ⟨.polynomial 45, [9, 66, 8, 72, 17, 25, 34], ⟨36, true, (94819/500000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (94819/500000)⟩, ⟨359, true, (118119/500000)⟩, ⟨149, true, (5153/40000)⟩, ⟨139, true, (32413/125000)⟩, ⟨45, true, (249327/1000000)⟩, ⟨138, true, (19337/125000)⟩, ⟨235, true, (417303/1000000)⟩, ⟨389, true, (4719/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [19, 67, 53, 0, 9, 68, 17], ⟨46, true, (631/4000)⟩⟩, ⟨.polynomial 61, [7, 67, 57, 72, 19, 21, 42], ⟨125, true, (101507/250000)⟩⟩, ⟨.polynomial 17, [70, 5, 67, 58, 22, 57, 45], ⟨569, true, (159869/1000000)⟩⟩, ⟨.polynomial 66, [77, 28, 26, 65, 74, 61, 39], ⟨47, true, (110929/1000000)⟩⟩, ⟨.polynomial 52, [5, 0, 24, 62, 27, 56, 48], ⟨479, true, (59841/500000)⟩⟩, ⟨.polynomial 62, [61, 67, 3, 63, 23, 57, 42], ⟨147, true, (84701/500000)⟩⟩, ⟨.polynomial 53, [15, 53, 11, 58, 63, 22, 36], ⟨357, true, (61107/500000)⟩⟩, ⟨.polynomial 68, [17, 53, 16, 66, 25, 31, 42], ⟨369, true, (221663/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (221663/1000000)⟩, ⟨357, true, (61107/500000)⟩, ⟨147, true, (84701/500000)⟩, ⟨479, true, (59841/500000)⟩, ⟨47, true, (110929/1000000)⟩, ⟨569, true, (159869/1000000)⟩, ⟨125, true, (101507/250000)⟩, ⟨46, true, (631/4000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [27, 54, 61, 0, 17, 5, 25], ⟨469, true, (111413/500000)⟩⟩, ⟨.polynomial 23, [20, 56, 13, 63, 79, 58, 42], ⟨78, true, (252009/1000000)⟩⟩, ⟨.polynomial 25, [63, 64, 66, 59, 19, 57, 43], ⟨178, true, (250659/1000000)⟩⟩, ⟨.polynomial 26, [26, 7, 69], ⟨34, true, (496433/1000000)⟩⟩, ⟨.polynomial 56, [12, 77, 4], ⟨39, true, (504301/1000000)⟩⟩, ⟨.polynomial 27, [12, 78, 4], ⟨49, true, (59197/125000)⟩⟩, ⟨.polynomial 63, [10, 4, 63], ⟨48, true, (227969/500000)⟩⟩, ⟨.polynomial 28, [83, 80, 12], ⟨59, true, (345869/1000000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (345869/1000000)⟩, ⟨48, true, (227969/500000)⟩, ⟨49, true, (59197/125000)⟩, ⟨39, true, (504301/1000000)⟩, ⟨34, true, (496433/1000000)⟩, ⟨178, true, (250659/1000000)⟩, ⟨78, true, (252009/1000000)⟩, ⟨469, true, (111413/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [74, 9, 68], ⟨345, true, (154107/500000)⟩⟩, ⟨.polynomial 57, [75, 30, 11], ⟨134, true, (614947/1000000)⟩⟩, ⟨.polynomial 33, [76, 30, 13], ⟨349, true, (431319/1000000)⟩⟩, ⟨.polynomial 34, [29], ⟨123, true, (437243/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (345893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [59, 79, 83, 35, 19, 77, 74], ⟨157, true, (220549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [53, 69, 71, 74, 10, 92, 91], ⟨37, true, (58569/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [54, 70, 72, 75, 33, 29, 87], ⟨237, true, (126017/500000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (126017/500000)⟩, ⟨37, true, (58569/200000)⟩, ⟨157, true, (220549/1000000)⟩, ⟨135, false, (345893/500000)⟩, ⟨123, true, (437243/1000000)⟩, ⟨349, true, (431319/1000000)⟩, ⟨134, true, (614947/1000000)⟩, ⟨345, true, (154107/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [55, 71, 73, 76, 6, 80, 29], ⟨137, true, (17669/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [56, 72, 74, 77, 6, 26, 32], ⟨379, true, (110323/500000)⟩⟩, ⟨.polynomial 36, [3, 22, 84], ⟨34, true, (248387/500000)⟩⟩, ⟨.polynomial 0, [3, 89, 85], ⟨234, true, (219017/500000)⟩⟩, ⟨.polynomial 38, [86, 3, 22], ⟨134, true, (307891/500000)⟩⟩, ⟨.polynomial 69, [87, 3, 24], ⟨349, true, (27083/62500)⟩⟩, ⟨.polynomial 3, [2, 86, 10, 13, 62], ⟨235, true, (20923/50000)⟩⟩, ⟨.polynomial 41, [11, 85, 95, 6, 59], ⟨138, true, (1241/8000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (1241/8000)⟩, ⟨235, true, (20923/50000)⟩, ⟨349, true, (27083/62500)⟩, ⟨134, true, (307891/500000)⟩, ⟨234, true, (219017/500000)⟩, ⟨34, true, (248387/500000)⟩, ⟨379, true, (110323/500000)⟩, ⟨137, true, (17669/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨138, true, (1241/8000)⟩, ⟨235, true, (20923/50000)⟩, ⟨349, true, (27083/62500)⟩, ⟨134, true, (307891/500000)⟩, ⟨234, true, (219017/500000)⟩, ⟨34, true, (248387/500000)⟩, ⟨379, true, (110323/500000)⟩, ⟨137, true, (17669/50000)⟩, ⟨237, true, (126017/500000)⟩, ⟨37, true, (58569/200000)⟩, ⟨157, true, (220549/1000000)⟩, ⟨135, false, (345893/500000)⟩, ⟨123, true, (437243/1000000)⟩, ⟨345, true, (154107/500000)⟩, ⟨59, true, (345869/1000000)⟩, ⟨48, true, (227969/500000)⟩, ⟨49, true, (59197/125000)⟩, ⟨39, true, (504301/1000000)⟩, ⟨178, true, (250659/1000000)⟩, ⟨469, true, (111413/500000)⟩, ⟨479, true, (59841/500000)⟩, ⟨46, true, (631/4000)⟩, ⟨149, true, (5153/40000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 23, 27, 31, 34, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [15, 44, 16, 45, 24], ⟨45, true, (250477/1000000)⟩⟩, ⟨.polynomial 43, [13, 23, 55, 4, 31], ⟨139, true, (65069/250000)⟩⟩, ⟨.polynomial 44, [5, 44, 0, 49, 13], ⟨149, true, (517/4000)⟩⟩, ⟨.polynomial 70, [20, 47, 17, 5, 37], ⟨359, true, (23813/100000)⟩⟩, ⟨.polynomial 45, [8, 65, 7, 71, 16, 25, 34], ⟨36, true, (47627/250000)⟩⟩, ⟨.polynomial 46, [18, 66, 52, 0, 8, 67, 16], ⟨46, true, (39557/250000)⟩⟩, ⟨.polynomial 61, [7, 66, 56, 71, 18, 20, 42], ⟨125, true, (406881/1000000)⟩⟩, ⟨.polynomial 17, [69, 5, 66, 57, 21, 56, 44], ⟨569, true, (160049/1000000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (160049/1000000)⟩, ⟨125, true, (406881/1000000)⟩, ⟨46, true, (39557/250000)⟩, ⟨36, true, (47627/250000)⟩, ⟨359, true, (23813/100000)⟩, ⟨149, true, (517/4000)⟩, ⟨139, true, (65069/250000)⟩, ⟨45, true, (250477/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [76, 28, 25, 64, 73, 60, 39], ⟨47, true, (4461/40000)⟩⟩, ⟨.polynomial 52, [5, 0, 23, 61, 26, 55, 47], ⟨479, true, (60253/500000)⟩⟩, ⟨.polynomial 62, [60, 66, 3, 62, 22, 56, 42], ⟨147, true, (84837/500000)⟩⟩, ⟨.polynomial 53, [14, 52, 11, 57, 62, 21, 36], ⟨357, true, (30613/250000)⟩⟩, ⟨.polynomial 68, [16, 52, 15, 65, 24, 31, 42], ⟨369, true, (55743/250000)⟩⟩, ⟨.polynomial 54, [26, 53, 60, 0, 16, 5, 24], ⟨469, true, (223707/1000000)⟩⟩, ⟨.polynomial 23, [19, 55, 13, 62, 78, 57, 42], ⟨78, true, (25249/100000)⟩⟩, ⟨.polynomial 55, [19, 33, 72, 63, 27, 58, 42], ⟨278, true, (114933/500000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (114933/500000)⟩, ⟨78, true, (25249/100000)⟩, ⟨469, true, (223707/1000000)⟩, ⟨369, true, (55743/250000)⟩, ⟨357, true, (30613/250000)⟩, ⟨147, true, (84837/500000)⟩, ⟨479, true, (60253/500000)⟩, ⟨47, true, (4461/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 25, [63, 64, 66, 59, 19, 57, 44], ⟨178, true, (62729/250000)⟩⟩, ⟨.polynomial 26, [26, 8, 69], ⟨34, true, (49737/100000)⟩⟩, ⟨.polynomial 56, [13, 77, 5], ⟨39, true, (6331/12500)⟩⟩, ⟨.polynomial 27, [13, 78, 5], ⟨49, true, (94987/200000)⟩⟩, ⟨.polynomial 63, [11, 5, 63], ⟨48, true, (91403/200000)⟩⟩, ⟨.polynomial 28, [83, 80, 13], ⟨59, true, (346049/1000000)⟩⟩, ⟨.polynomial 30, [78, 6, 65], ⟨248, true, (207933/500000)⟩⟩, ⟨.polynomial 32, [75, 11, 69], ⟨345, true, (77113/250000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (77113/250000)⟩, ⟨248, true, (207933/500000)⟩, ⟨59, true, (346049/1000000)⟩, ⟨48, true, (91403/200000)⟩, ⟨49, true, (94987/200000)⟩, ⟨39, true, (6331/12500)⟩, ⟨34, true, (49737/100000)⟩, ⟨178, true, (62729/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [76, 31, 13], ⟨134, true, (308027/500000)⟩⟩, ⟨.polynomial 33, [77, 31, 15], ⟨349, true, (54269/125000)⟩⟩, ⟨.polynomial 34, [30], ⟨123, true, (219017/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (172887/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 81, 87, 95, 92, 29, 24], ⟨356, true, (328403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [62, 81, 85, 37, 22, 79, 76], ⟨157, true, (220669/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 70, 83, 85, 34, 5, 4], ⟨346, true, (234351/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [57, 72, 74, 77, 13, 95, 94], ⟨37, true, (73267/250000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (73267/250000)⟩, ⟨346, true, (234351/500000)⟩, ⟨157, true, (220669/1000000)⟩, ⟨356, true, (328403/1000000)⟩, ⟨135, false, (172887/250000)⟩, ⟨123, true, (219017/500000)⟩, ⟨349, true, (54269/125000)⟩, ⟨134, true, (308027/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨37, true, (73267/250000)⟩, ⟨346, true, (234351/500000)⟩, ⟨157, true, (220669/1000000)⟩, ⟨356, true, (328403/1000000)⟩, ⟨135, false, (172887/250000)⟩, ⟨123, true, (219017/500000)⟩, ⟨134, true, (308027/500000)⟩, ⟨345, true, (77113/250000)⟩, ⟨248, true, (207933/500000)⟩, ⟨59, true, (346049/1000000)⟩, ⟨48, true, (91403/200000)⟩, ⟨49, true, (94987/200000)⟩, ⟨39, true, (6331/12500)⟩, ⟨178, true, (62729/250000)⟩, ⟨147, true, (84837/500000)⟩, ⟨479, true, (60253/500000)⟩, ⟨47, true, (4461/40000)⟩, ⟨46, true, (39557/250000)⟩, ⟨149, true, (517/4000)⟩, ⟨138, true, (1241/8000)⟩, ⟨235, true, (20923/50000)⟩, ⟨234, true, (219017/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 21, 22, 23, 26, 29, 32, 33, 36, 55, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [25, 34, 36, 39, 21, 20, 50], ⟨237, true, (126249/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [26, 35, 37, 40, 7, 44, 20], ⟨137, true, (353869/1000000)⟩⟩, ⟨.polynomial 36, [2, 18, 47], ⟨34, true, (497593/1000000)⟩⟩, ⟨.polynomial 0, [2, 51, 48], ⟨234, true, (219249/500000)⟩⟩, ⟨.polynomial 38, [49, 2, 18], ⟨134, true, (616543/1000000)⟩⟩, ⟨.polynomial 40, [64, 16, 61, 2, 37], ⟨24, true, (11017/50000)⟩⟩, ⟨.polynomial 1, [65, 15, 62, 61, 38], ⟨25, true, (54171/250000)⟩⟩, ⟨.polynomial 3, [3, 50, 12, 14, 33], ⟨235, true, (209569/500000)⟩⟩]
def state49 : List Endpoint := [⟨235, true, (209569/500000)⟩, ⟨25, true, (54171/250000)⟩, ⟨24, true, (11017/50000)⟩, ⟨134, true, (616543/1000000)⟩, ⟨234, true, (219249/500000)⟩, ⟨34, true, (497593/1000000)⟩, ⟨137, true, (353869/1000000)⟩, ⟨237, true, (126249/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [13, 49, 58, 6, 30], ⟨138, true, (9711/62500)⟩⟩, ⟨.polynomial 64, [19, 46, 20, 47, 32], ⟨45, true, (50233/200000)⟩⟩, ⟨.polynomial 43, [15, 28, 56, 5, 38], ⟨139, true, (260847/1000000)⟩⟩, ⟨.polynomial 45, [7, 64, 6, 69, 16, 28, 39], ⟨36, true, (9551/50000)⟩⟩, ⟨.polynomial 46, [19, 65, 52, 0, 7, 66, 16], ⟨46, true, (158509/1000000)⟩⟩, ⟨.polynomial 65, [8, 64, 55, 24, 14, 65, 45], ⟨146, true, (34941/200000)⟩⟩, ⟨.polynomial 48, [57, 65, 56, 23, 17, 66, 46], ⟨156, true, (26967/200000)⟩⟩, ⟨.polynomial 17, [69, 4, 66, 58, 24, 57, 48], ⟨569, true, (32031/200000)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (32031/200000)⟩, ⟨156, true, (26967/200000)⟩, ⟨146, true, (34941/200000)⟩, ⟨46, true, (158509/1000000)⟩, ⟨36, true, (9551/50000)⟩, ⟨139, true, (260847/1000000)⟩, ⟨45, true, (50233/200000)⟩, ⟨138, true, (9711/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [75, 31, 28, 64, 72, 61, 45], ⟨47, true, (13987/125000)⟩⟩, ⟨.polynomial 53, [12, 51, 8, 56, 61, 19, 41], ⟨357, true, (3831/31250)⟩⟩, ⟨.polynomial 71, [62, 65, 26, 60, 68, 4, 48], ⟨168, true, (48161/500000)⟩⟩, ⟨.polynomial 23, [16, 53, 9, 60, 74, 55, 46], ⟨78, true, (63197/250000)⟩⟩, ⟨.polynomial 55, [16, 33, 69, 61, 25, 56, 46], ⟨278, true, (230211/1000000)⟩⟩, ⟨.polynomial 72, [9, 74, 63], ⟨13, true, (18851/50000)⟩⟩, ⟨.polynomial 73, [9, 75, 8], ⟨14, true, (213107/500000)⟩⟩, ⟨.polynomial 63, [6, 3, 59], ⟨48, true, (114421/250000)⟩⟩]
def state51 : List Endpoint := [⟨48, true, (114421/250000)⟩, ⟨14, true, (213107/500000)⟩, ⟨13, true, (18851/50000)⟩, ⟨278, true, (230211/1000000)⟩, ⟨78, true, (63197/250000)⟩, ⟨168, true, (48161/500000)⟩, ⟨357, true, (3831/31250)⟩, ⟨47, true, (13987/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨48, true, (114421/250000)⟩, ⟨14, true, (213107/500000)⟩, ⟨13, true, (18851/50000)⟩, ⟨278, true, (230211/1000000)⟩, ⟨78, true, (63197/250000)⟩, ⟨168, true, (48161/500000)⟩, ⟨357, true, (3831/31250)⟩, ⟨569, true, (32031/200000)⟩, ⟨156, true, (26967/200000)⟩, ⟨235, true, (209569/500000)⟩, ⟨25, true, (54171/250000)⟩, ⟨24, true, (11017/50000)⟩, ⟨234, true, (219249/500000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 16, 17, 18, 20, 49, 51, 55, 58, 59, 60, 62, 63, 66, 68, 69, 70, 72, 74, 75, 77, 78, 80, 81, 83] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [29, 28, 8], ⟨15, true, (64167/200000)⟩⟩, ⟨.polynomial 28, [30, 28, 8], ⟨59, true, (69231/200000)⟩⟩, ⟨.polynomial 30, [27, 5, 20], ⟨248, true, (416211/1000000)⟩⟩, ⟨.polynomial 32, [26, 9, 23], ⟨345, true, (19287/62500)⟩⟩, ⟨.polynomial 34, [16], ⟨123, true, (219249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [19, 25, 11, 28, 7, 6, 4], ⟨17, true, (359411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [19, 22, 24, 26, 17, 16, 37], ⟨27, true, (152713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [20, 23, 25, 27, 19, 16, 33], ⟨237, true, (252769/1000000)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (252769/1000000)⟩, ⟨27, true, (152713/1000000)⟩, ⟨17, true, (359411/1000000)⟩, ⟨123, true, (219249/500000)⟩, ⟨345, true, (19287/62500)⟩, ⟨248, true, (416211/1000000)⟩, ⟨59, true, (69231/200000)⟩, ⟨15, true, (64167/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-18851/50000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-114421/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-69231/200000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-219249/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-219249/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-416211/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((43213/62500),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((721/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-32031/200000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-252769/1000000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-359411/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-63197/250000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-3831/31250),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-48161/500000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (5,0,2,7,4) true (1347921/1000000)
end CoordinateRelation32
def factor32 : Polynomial := [((-172326763428491/251000000000000),[4, 9]), ((172326763428491/251000000000000),[3, 4]), ((-166001407571509/251000000000000),[9]), ((172326763428491/251000000000000),[8]), ((-172326763428491/251000000000000),[]), ((166001407571509/251000000000000),[3, 8]), ((1347921/1000000),[0]), ((-1347921/1000000),[0, 8])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (18851/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((18851/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (114421/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((114421/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (69231/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((69231/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (219249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((219249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (219249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((219249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (416211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((416211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, true, (19287/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((19287/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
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
  · have he := hb (⟨569, true, (32031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((32031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (252769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((252769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (359411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((359411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (63197/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((63197/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (3831/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((3831/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (48161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((48161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 0 2 7 4 true (2327/5000) (3907/10000) (3049/10000) (1347921/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (2327/5000) (54171/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨25, true, (54171/250000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (3907/10000) (152713/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (152713/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨247, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨45, false, (166001407571509/251000000000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((166001407571509/251000000000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,7)) :=
      Bracket.read_sound (b := (4,5,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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

def terminalBox : Box := [((142159/1000000),(240561/1000000)), ((230159/1000000),(299217/1000000)), ((135713/200000),(396247/500000)), ((149591/250000),(133017/200000)), ((383/625),(133017/200000)), ((131561/200000),(159193/200000)), ((177593/1000000),(57087/250000)), ((111399/250000),(564269/1000000)), ((147641/200000),(875083/1000000)), ((376293/1000000),(578489/1000000)), ((839081/1000000),1), ((165381/1000000),(207401/1000000)), ((104641/500000),(261567/1000000)), ((466281/500000),1)]

def box0 : Box := [((31/251),(446349/1000000)), ((31/251),(23513/62500)), ((38987/62500),(220/251)), ((582343/1000000),(220/251)), ((529671/1000000),(220/251)), ((582343/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(418811/1000000)), ((31/251),(481563/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(446349/1000000)⟩, ⟨1,3,true,(581189/1000000)⟩, ⟨1,11,false,(418811/1000000)⟩, ⟨2,12,false,(481563/1000000)⟩, ⟨3,1,false,(23513/62500)⟩, ⟨3,2,true,(38987/62500)⟩, ⟨3,3,true,(582343/1000000)⟩, ⟨4,5,true,(582343/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(446349/1000000)), ((31/251),(23513/62500)), ((38987/62500),(220/251)), ((149591/250000),(220/251)), ((529671/1000000),(133017/200000)), ((582343/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((782907/1000000),1), ((31/251),(3403/10000)), ((104641/500000),(481563/1000000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(149591/250000)⟩, ⟨5,10,true,(72187/100000)⟩, ⟨5,11,false,(100409/250000)⟩, ⟨6,12,true,(104641/500000)⟩, ⟨7,10,true,(782907/1000000)⟩, ⟨8,4,false,(368397/500000)⟩, ⟨9,4,false,(133017/200000)⟩, ⟨9,11,false,(3403/10000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(446349/1000000)), ((31/251),(23513/62500)), ((38987/62500),(220/251)), ((149591/250000),(220/251)), ((529671/1000000),(133017/200000)), ((582343/1000000),(159193/200000)), ((69149/500000),(185407/500000)), ((88279/250000),(564269/1000000)), ((406833/1000000),(220/251)), ((335687/1000000),(161721/250000)), ((782907/1000000),1), ((31/251),(3403/10000)), ((104641/500000),(208753/500000)), ((426799/500000),1)]
def cutGroup2 : List Cut := [⟨10,5,false,(159193/200000)⟩, ⟨10,12,false,(88483/200000)⟩, ⟨10,13,true,(426799/500000)⟩, ⟨11,12,false,(208753/500000)⟩, ⟨12,6,true,(69149/500000)⟩, ⟨13,6,false,(185407/500000)⟩, ⟨13,7,false,(564269/1000000)⟩, ⟨14,9,true,(335687/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(54667/200000)), ((31/251),(23513/62500)), ((38987/62500),(220/251)), ((149591/250000),(220/251)), ((529671/1000000),(133017/200000)), ((582343/1000000),(159193/200000)), ((177593/1000000),(57087/250000)), ((111399/250000),(564269/1000000)), ((66809/125000),(875083/1000000)), ((376293/1000000),(161721/250000)), ((782907/1000000),1), ((31/251),(3403/10000)), ((104641/500000),(208753/500000)), ((426799/500000),1)]
def cutGroup3 : List Cut := [⟨15,0,false,(38591/100000)⟩, ⟨15,8,true,(66809/125000)⟩, ⟨16,8,false,(875083/1000000)⟩, ⟨17,9,true,(376293/1000000)⟩, ⟨18,0,false,(54667/200000)⟩, ⟨18,6,false,(57087/250000)⟩, ⟨18,7,true,(111399/250000)⟩, ⟨19,6,true,(177593/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(54667/200000)), ((31/251),(23513/62500)), ((38987/62500),(430851/500000)), ((149591/250000),(159193/200000)), ((529671/1000000),(133017/200000)), ((149591/250000),(159193/200000)), ((177593/1000000),(57087/250000)), ((111399/250000),(564269/1000000)), ((147641/200000),(875083/1000000)), ((376293/1000000),(645473/1000000)), ((782907/1000000),1), ((31/251),(3403/10000)), ((104641/500000),(208753/500000)), ((426799/500000),1)]
def cutGroup4 : List Cut := [⟨20,8,true,(605903/1000000)⟩, ⟨20,9,false,(645473/1000000)⟩, ⟨21,8,true,(685631/1000000)⟩, ⟨22,8,true,(147641/200000)⟩, ⟨23,5,true,(117091/200000)⟩, ⟨24,3,false,(159193/200000)⟩, ⟨24,5,true,(149591/250000)⟩, ⟨25,2,false,(430851/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(52139/200000)), ((69149/500000),(299217/1000000)), ((38987/62500),(430851/500000)), ((149591/250000),(133017/200000)), ((149591/250000),(133017/200000)), ((131561/200000),(159193/200000)), ((177593/1000000),(57087/250000)), ((111399/250000),(564269/1000000)), ((147641/200000),(875083/1000000)), ((376293/1000000),(645473/1000000)), ((839081/1000000),1), ((31/251),(3403/10000)), ((104641/500000),(208753/500000)), ((862811/1000000),1)]
def cutGroup5 : List Cut := [⟨26,1,true,(69149/500000)⟩, ⟨27,5,true,(131561/200000)⟩, ⟨28,3,false,(133017/200000)⟩, ⟨28,4,true,(149591/250000)⟩, ⟨29,0,false,(52139/200000)⟩, ⟨29,13,true,(862811/1000000)⟩, ⟨30,1,false,(299217/1000000)⟩, ⟨30,10,true,(839081/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((142159/1000000),(240561/1000000)), ((230159/1000000),(299217/1000000)), ((38987/62500),(396247/500000)), ((149591/250000),(133017/200000)), ((383/625),(133017/200000)), ((131561/200000),(159193/200000)), ((177593/1000000),(57087/250000)), ((111399/250000),(564269/1000000)), ((147641/200000),(875083/1000000)), ((376293/1000000),(578489/1000000)), ((839081/1000000),1), ((31/251),(207401/1000000)), ((104641/500000),(261567/1000000)), ((862811/1000000),1)]
def cutGroup6 : List Cut := [⟨31,2,false,(396247/500000)⟩, ⟨32,9,false,(578489/1000000)⟩, ⟨33,0,true,(142159/1000000)⟩, ⟨34,1,true,(230159/1000000)⟩, ⟨1,11,false,(207401/1000000)⟩, ⟨2,0,false,(240561/1000000)⟩, ⟨2,4,true,(383/625)⟩, ⟨2,12,false,(261567/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨2,13,true,(466281/500000)⟩, ⟨35,2,true,(135713/200000)⟩, ⟨35,11,true,(165381/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor3.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor3 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_false p hbox hs hstate52


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmmm
