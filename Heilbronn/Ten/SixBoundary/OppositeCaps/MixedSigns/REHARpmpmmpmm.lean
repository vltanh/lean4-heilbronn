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

/-! The scalar contradiction of the HA/RE route Rpmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpmm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (1,7,8) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14439987549887/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (485825527/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274277944917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274277944917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 1 6 8 9
def clause : Clause := [[(-1,[168, 59]), (1,[689, 15]), (-1,[189, 56]), (-1,[169, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 5 1 6
def clause : Clause := [[(1,[15, 246]), (-1,[156, 24]), (-1,[16, 245]), (-1,[56, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(1,[357, 148]), (-1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [[(-1,[234, 578]), (-1,[347, 258]), (-1,[247, 358]), (1,[237, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 2 3 4 5
def clause : Clause := [[(-1,[234, 578]), (1,[345, 278]), (-1,[245, 378]), (-1,[235, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (-1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (-1,[346, 29]), (-1,[46, 239]), (1,[36, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 4 5 7 8 9
def clause : Clause := [[(-1,[578, 349]), (1,[789, 345]), (-1,[589, 347]), (-1,[579, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 0 2 3 1
def clause : Clause := [[(-1,[23, 169]), (1,[123, 69]), (-1,[13, 269]), (-1,[12, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [[(-1,[23, 147]), (1,[123, 47]), (-1,[13, 247]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 63, 61], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [14, 54, 42], ⟨237, false, (47399/100000)⟩⟩, ⟨.polynomial 2, [68, 37, 67, 39, 22], ⟨358, true, (102133/1000000)⟩⟩, ⟨.polynomial 3, [61, 41, 60, 47, 6], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 4, [61, 44, 60, 47, 17], ⟨138, true, (114571/1000000)⟩⟩, ⟨.polynomial 5, [49, 41, 47, 43, 8], ⟨356, true, (49551/250000)⟩⟩, ⟨.polynomial 6, [60, 47, 59, 49, 19], ⟨147, true, (76277/500000)⟩⟩, ⟨.polynomial 7, [61, 38, 59, 40, 8], ⟨245, true, (124507/500000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (124507/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨356, true, (49551/250000)⟩, ⟨138, true, (114571/1000000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 39, 72, 5, 12], ⟨58, true, (70409/200000)⟩⟩, ⟨.polynomial 9, [75, 39, 71, 53, 28], ⟨359, true, (9609/50000)⟩⟩, ⟨.polynomial 10, [64, 46, 58, 53, 21], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 11, [61, 47, 59, 49, 22], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 12, [50, 35, 48, 38, 11], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 13, [45, 78, 38, 80, 41, 79, 15], ⟨37, true, (114339/500000)⟩⟩, ⟨.polynomial 14, [62, 5, 38, 86, 61, 77, 29], ⟨268, true, (113393/1000000)⟩⟩, ⟨.polynomial 15, [51, 77, 38, 81, 2, 78, 30], ⟨369, true, (65583/500000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (65583/500000)⟩, ⟨268, true, (113393/1000000)⟩, ⟨37, true, (114339/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨359, true, (9609/50000)⟩, ⟨58, true, (70409/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 78, 38, 79, 39, 7, 31], ⟨689, true, (51013/500000)⟩⟩, ⟨.polynomial 17, [9, 78, 50, 87, 71, 80, 23], ⟨46, true, (103663/1000000)⟩⟩, ⟨.polynomial 18, [6, 91, 79, 10, 81, 72, 33], ⟨246, true, (145119/1000000)⟩⟩, ⟨.polynomial 19, [85, 64, 13, 87, 82, 74, 24], ⟨36, true, (124357/1000000)⟩⟩, ⟨.polynomial 20, [92, 56, 83, 77, 90, 58, 41], ⟨256, true, (69211/500000)⟩⟩, ⟨.polynomial 21, [13, 16, 52, 78, 73, 59, 24], ⟨258, true, (7249/25000)⟩⟩, ⟨.polynomial 22, [3, 9, 67, 65, 73, 58, 33], ⟨469, true, (29117/200000)⟩⟩, ⟨.polynomial 23, [2, 10, 68, 61, 72, 59, 34], ⟨569, true, (69787/500000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (69787/500000)⟩, ⟨469, true, (29117/200000)⟩, ⟨258, true, (7249/25000)⟩, ⟨256, true, (69211/500000)⟩, ⟨36, true, (124357/1000000)⟩, ⟨246, true, (145119/1000000)⟩, ⟨46, true, (103663/1000000)⟩, ⟨689, true, (51013/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 58, 49, 63, 52, 14, 26], ⟨379, true, (27253/200000)⟩⟩, ⟨.polynomial 25, [50, 68, 60, 58, 22, 18, 26], ⟨357, true, (25477/250000)⟩⟩, ⟨.polynomial 26, [100, 58, 92, 79, 98, 67, 38], ⟨47, true, (49177/500000)⟩⟩, ⟨.polynomial 27, [85, 52, 68, 5, 80, 24, 29], ⟨237, true, (3991/25000)⟩⟩, ⟨.polynomial 28, [95, 53, 92, 63, 94, 56, 32], ⟨78, true, (206153/1000000)⟩⟩, ⟨.polynomial 29, [87, 54, 21, 64, 25, 57, 33], ⟨278, true, (31061/200000)⟩⟩, ⟨.polynomial 30, [63, 65, 68, 58, 73, 55, 34], ⟨178, true, (234759/1000000)⟩⟩, ⟨.polynomial 31, [17, 4, 72], ⟨34, true, (6563/15625)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (6563/15625)⟩, ⟨178, true, (234759/1000000)⟩, ⟨278, true, (31061/200000)⟩, ⟨78, true, (206153/1000000)⟩, ⟨237, true, (3991/25000)⟩, ⟨47, true, (49177/500000)⟩, ⟨357, true, (25477/250000)⟩, ⟨379, true, (27253/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [14, 93, 21], ⟨14, true, (349217/1000000)⟩⟩, ⟨.polynomial 33, [96, 92, 9], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 34, [6, 87, 75], ⟨234, true, (8641/25000)⟩⟩, ⟨.polynomial 35, [16, 80, 12], ⟨249, true, (47963/125000)⟩⟩, ⟨.polynomial 36, [89, 6, 64], ⟨248, true, (68261/200000)⟩⟩, ⟨.polynomial 37, [16, 85, 25], ⟨125, true, (355817/1000000)⟩⟩, ⟨.polynomial 38, [17, 83, 14], ⟨259, true, (92749/250000)⟩⟩, ⟨.polynomial 39, [87, 24, 63], ⟨128, true, (299393/1000000)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (299393/1000000)⟩, ⟨259, true, (92749/250000)⟩, ⟨125, true, (355817/1000000)⟩, ⟨248, true, (68261/200000)⟩, ⟨249, true, (47963/125000)⟩, ⟨234, true, (8641/25000)⟩, ⟨59, true, (162787/500000)⟩, ⟨14, true, (349217/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [25, 85, 23], ⟨289, true, (308419/1000000)⟩⟩, ⟨.polynomial 41, [82, 15, 73], ⟨345, true, (71977/250000)⟩⟩, ⟨.polynomial 42, [83, 17, 69], ⟨349, true, (64453/200000)⟩⟩, ⟨.polynomial 43, [36, 71, 12], ⟨148, true, (480313/1000000)⟩⟩, ⟨.polynomial 44, [9], ⟨123, true, (8641/25000)⟩⟩, ⟨.polynomial 45, [3], ⟨135, false, (178023/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 35, 107, 28, 120, 11, 1], ⟨236, true, (158983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [65, 36, 108, 29, 116, 10, 7], ⟨268, true, (152081/1000000)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (152081/1000000)⟩, ⟨236, true, (158983/1000000)⟩, ⟨135, false, (178023/250000)⟩, ⟨123, true, (8641/25000)⟩, ⟨148, true, (480313/1000000)⟩, ⟨349, true, (64453/200000)⟩, ⟨345, true, (71977/250000)⟩, ⟨289, true, (308419/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨268, true, (152081/1000000)⟩, ⟨236, true, (158983/1000000)⟩, ⟨135, false, (178023/250000)⟩, ⟨123, true, (8641/25000)⟩, ⟨148, true, (480313/1000000)⟩, ⟨349, true, (64453/200000)⟩, ⟨345, true, (71977/250000)⟩, ⟨289, true, (308419/1000000)⟩, ⟨259, true, (92749/250000)⟩, ⟨125, true, (355817/1000000)⟩, ⟨248, true, (68261/200000)⟩, ⟨249, true, (47963/125000)⟩, ⟨234, true, (8641/25000)⟩, ⟨59, true, (162787/500000)⟩, ⟨14, true, (349217/1000000)⟩, ⟨34, true, (6563/15625)⟩, ⟨178, true, (234759/1000000)⟩, ⟨78, true, (206153/1000000)⟩, ⟨47, true, (49177/500000)⟩, ⟨256, true, (69211/500000)⟩, ⟨36, true, (124357/1000000)⟩, ⟨46, true, (103663/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨359, true, (9609/50000)⟩, ⟨245, true, (124507/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨356, true, (49551/250000)⟩, ⟨138, true, (114571/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 27, 28, 30, 32, 36, 37, 38, 40, 41, 42, 43, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 91, 93, 94, 96, 101, 102, 104, 107, 108, 109, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [48, 24, 76, 21, 13, 57, 54], ⟨569, true, (140119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [48, 56, 18, 19, 87, 13, 74], ⟨237, true, (162167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [47, 25, 78, 79, 87, 28, 74], ⟨246, true, (29639/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [48, 26, 79, 80, 18, 9, 70], ⟨346, true, (173749/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [48, 3, 78, 81, 52, 64, 60], ⟨146, false, (510271/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [48, 71, 76, 3, 16, 10], ⟨479, true, (99479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [49, 72, 77, 4, 15, 70, 66], ⟨157, true, (106737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [48, 70, 77, 8, 18, 12, 63], ⟨469, true, (166269/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (166269/1000000)⟩, ⟨157, true, (106737/500000)⟩, ⟨479, true, (99479/1000000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨346, true, (173749/500000)⟩, ⟨246, true, (29639/125000)⟩, ⟨237, true, (162167/1000000)⟩, ⟨569, true, (140119/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [49, 71, 78, 9, 17, 72], ⟨156, true, (4991/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 72, 79, 10, 17, 34, 63], ⟨569, true, (36537/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 73, 80, 11, 17, 71, 60], ⟨689, true, (61677/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 35, 81, 8, 84, 76, 40], ⟨368, true, (19767/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 4, 80, 9, 95, 26, 87], ⟨16, true, (24037/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [49, 4, 83, 32, 84, 72, 40], ⟨467, true, (1609/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [47, 67, 69, 73, 29, 93, 92], ⟨37, true, (27467/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [48, 68, 70, 74, 82, 79, 44], ⟨137, true, (313107/1000000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (313107/1000000)⟩, ⟨37, true, (27467/100000)⟩, ⟨467, true, (1609/15625)⟩, ⟨16, true, (24037/200000)⟩, ⟨368, true, (19767/200000)⟩, ⟨689, true, (61677/500000)⟩, ⟨569, true, (36537/250000)⟩, ⟨156, true, (4991/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [49, 69, 71, 75, 12, 44, 4], ⟨367, true, (1453/8000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [50, 70, 72, 76, 22, 42, 78], ⟨379, true, (171131/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 34, 73, 45, 30, 21, 91], ⟨237, true, (25371/125000)⟩⟩, ⟨.polynomial 46, [27, 59], ⟨359, true, (5499/25000)⟩⟩, ⟨.polynomial 47, [5, 38, 86], ⟨34, true, (58253/125000)⟩⟩, ⟨.polynomial 48, [41, 8, 84], ⟨13, true, (168771/500000)⟩⟩, ⟨.polynomial 0, [99, 9, 13], ⟨15, true, (8449/25000)⟩⟩, ⟨.polynomial 0, [68, 100, 10], ⟨156, false, (89361/200000)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (89361/200000)⟩, ⟨15, true, (8449/25000)⟩, ⟨13, true, (168771/500000)⟩, ⟨34, true, (58253/125000)⟩, ⟨359, true, (5499/25000)⟩, ⟨237, true, (25371/125000)⟩, ⟨379, true, (171131/1000000)⟩, ⟨367, true, (1453/8000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [101, 98, 14], ⟨59, true, (83037/250000)⟩⟩, ⟨.polynomial 1, [6, 96, 91], ⟨234, true, (48621/125000)⟩⟩, ⟨.polynomial 50, [27, 94, 48], ⟨239, true, (383149/1000000)⟩⟩, ⟨.polynomial 51, [24, 95, 19], ⟨249, true, (496381/1000000)⟩⟩, ⟨.polynomial 52, [47, 96, 18], ⟨259, true, (37757/100000)⟩⟩, ⟨.polynomial 53, [99, 29, 81], ⟨128, true, (338081/1000000)⟩⟩, ⟨.polynomial 54, [30, 98, 19], ⟨289, true, (73687/200000)⟩⟩, ⟨.polynomial 55, [97, 15, 58], ⟨134, true, (558661/1000000)⟩⟩]
def state9 : List Endpoint := [⟨134, true, (558661/1000000)⟩, ⟨289, true, (73687/200000)⟩, ⟨128, true, (338081/1000000)⟩, ⟨259, true, (37757/100000)⟩, ⟨249, true, (496381/1000000)⟩, ⟨239, true, (383149/1000000)⟩, ⟨234, true, (48621/125000)⟩, ⟨59, true, (83037/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨134, true, (558661/1000000)⟩, ⟨289, true, (73687/200000)⟩, ⟨128, true, (338081/1000000)⟩, ⟨259, true, (37757/100000)⟩, ⟨249, true, (496381/1000000)⟩, ⟨239, true, (383149/1000000)⟩, ⟨234, true, (48621/125000)⟩, ⟨59, true, (83037/250000)⟩, ⟨156, false, (89361/200000)⟩, ⟨15, true, (8449/25000)⟩, ⟨13, true, (168771/500000)⟩, ⟨34, true, (58253/125000)⟩, ⟨359, true, (5499/25000)⟩, ⟨237, true, (25371/125000)⟩, ⟨379, true, (171131/1000000)⟩, ⟨367, true, (1453/8000)⟩, ⟨137, true, (313107/1000000)⟩, ⟨467, true, (1609/15625)⟩, ⟨16, true, (24037/200000)⟩, ⟨157, true, (106737/500000)⟩, ⟨479, true, (99479/1000000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨246, true, (29639/125000)⟩, ⟨135, false, (178023/250000)⟩, ⟨123, true, (8641/25000)⟩, ⟨148, true, (480313/1000000)⟩, ⟨345, true, (71977/250000)⟩, ⟨248, true, (68261/200000)⟩, ⟨178, true, (234759/1000000)⟩, ⟨47, true, (49177/500000)⟩, ⟨46, true, (103663/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 25, 26, 27, 29, 34, 35, 36, 38, 42, 48, 50, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [62, 15, 17], ⟨346, true, (377601/1000000)⟩⟩, ⟨.polynomial 57, [63, 15, 21], ⟨349, true, (36361/100000)⟩⟩, ⟨.polynomial 3, [8, 62, 26, 28, 37], ⟨235, true, (34859/100000)⟩⟩, ⟨.polynomial 58, [27, 61, 71, 19, 34], ⟨138, true, (517/4000)⟩⟩, ⟨.polynomial 59, [72, 18, 9, 62, 35], ⟨389, true, (108753/1000000)⟩⟩, ⟨.polynomial 5, [31, 64, 4, 65, 40], ⟨356, true, (51747/200000)⟩⟩, ⟨.polynomial 6, [73, 68, 72, 6, 50], ⟨147, true, (156019/1000000)⟩⟩, ⟨.polynomial 60, [73, 5, 11, 69, 51], ⟨479, true, (60591/500000)⟩⟩]
def state10 : List Endpoint := [⟨479, true, (60591/500000)⟩, ⟨147, true, (156019/1000000)⟩, ⟨356, true, (51747/200000)⟩, ⟨389, true, (108753/1000000)⟩, ⟨138, true, (517/4000)⟩, ⟨235, true, (34859/100000)⟩, ⟨349, true, (36361/100000)⟩, ⟨346, true, (377601/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [75, 63, 35, 65, 41], ⟨245, true, (129617/500000)⟩⟩, ⟨.polynomial 61, [18, 68, 27, 69, 57], ⟨156, true, (36019/250000)⟩⟩, ⟨.polynomial 62, [20, 62, 80, 70, 55], ⟨139, true, (611/5000)⟩⟩, ⟨.polynomial 63, [11, 63, 0, 68, 34], ⟨149, true, (23539/250000)⟩⟩, ⟨.polynomial 12, [72, 61, 71, 64, 20], ⟨139, true, (25921/200000)⟩⟩, ⟨.polynomial 64, [38, 62, 1, 63, 34], ⟨189, true, (1047/10000)⟩⟩, ⟨.polynomial 15, [73, 21, 63, 87, 1, 85, 59], ⟨369, true, (69851/500000)⟩⟩, ⟨.polynomial 65, [21, 33, 15, 91, 39, 45, 54], ⟨36, true, (15349/100000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (15349/100000)⟩, ⟨369, true, (69851/500000)⟩, ⟨189, true, (1047/10000)⟩, ⟨139, true, (25921/200000)⟩, ⟨149, true, (23539/250000)⟩, ⟨139, true, (611/5000)⟩, ⟨156, true, (36019/250000)⟩, ⟨245, true, (129617/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [42, 34, 73, 0, 16, 87, 39], ⟨46, true, (5927/40000)⟩⟩, ⟨.polynomial 67, [28, 80, 16, 91, 0, 22, 55], ⟨36, true, (30857/200000)⟩⟩, ⟨.polynomial 68, [18, 81, 77, 22, 17, 82, 59], ⟨146, true, (88471/500000)⟩⟩, ⟨.polynomial 20, [97, 78, 90, 43, 95, 79, 67], ⟨256, true, (147813/1000000)⟩⟩, ⟨.polynomial 22, [42, 7, 83, 20, 24, 79, 62], ⟨469, true, (19523/100000)⟩⟩, ⟨.polynomial 23, [1, 8, 84, 81, 24, 80, 63], ⟨569, true, (156867/1000000)⟩⟩, ⟨.polynomial 69, [22, 73, 18, 78, 83, 41, 55], ⟨357, true, (3479/31250)⟩⟩, ⟨.polynomial 70, [29, 51, 90, 81, 47, 76, 58], ⟨278, true, (99529/500000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (99529/500000)⟩, ⟨357, true, (3479/31250)⟩, ⟨569, true, (156867/1000000)⟩, ⟨469, true, (19523/100000)⟩, ⟨256, true, (147813/1000000)⟩, ⟨146, true, (88471/500000)⟩, ⟨36, true, (30857/200000)⟩, ⟨46, true, (5927/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [81, 82, 84, 77, 24, 75, 60], ⟨178, true, (239621/1000000)⟩⟩, ⟨.polynomial 32, [8, 43, 6], ⟨14, true, (222651/500000)⟩⟩, ⟨.polynomial 71, [97, 44, 16], ⟨15, true, (357261/1000000)⟩⟩, ⟨.polynomial 33, [98, 96, 5], ⟨59, true, (342867/1000000)⟩⟩, ⟨.polynomial 35, [50, 91, 7], ⟨249, true, (262671/500000)⟩⟩, ⟨.polynomial 36, [95, 5, 82], ⟨248, true, (192529/500000)⟩⟩, ⟨.polynomial 37, [10, 95, 20], ⟨125, true, (384889/1000000)⟩⟩, ⟨.polynomial 38, [11, 94, 9], ⟨259, true, (4971/12500)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (4971/12500)⟩, ⟨125, true, (384889/1000000)⟩, ⟨248, true, (192529/500000)⟩, ⟨249, true, (262671/500000)⟩, ⟨59, true, (342867/1000000)⟩, ⟨15, true, (357261/1000000)⟩, ⟨14, true, (222651/500000)⟩, ⟨178, true, (239621/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [94, 9, 88], ⟨345, true, (18583/62500)⟩⟩, ⟨.polynomial 72, [95, 49, 26], ⟨134, true, (281063/500000)⟩⟩, ⟨.polynomial 42, [96, 48, 26], ⟨349, true, (385313/1000000)⟩⟩, ⟨.polynomial 44, [41], ⟨123, true, (48621/125000)⟩⟩, ⟨.polynomial 45, [3], ⟨135, false, (43917/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [85, 96, 55, 19, 10, 97], ⟨156, true, (29359/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [85, 19, 56, 21, 118, 44, 2], ⟨236, true, (198481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [86, 20, 57, 22, 114, 9, 41], ⟨268, true, (187843/1000000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (187843/1000000)⟩, ⟨236, true, (198481/1000000)⟩, ⟨156, true, (29359/200000)⟩, ⟨135, false, (43917/62500)⟩, ⟨123, true, (48621/125000)⟩, ⟨349, true, (385313/1000000)⟩, ⟨134, true, (281063/500000)⟩, ⟨345, true, (18583/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨268, true, (187843/1000000)⟩, ⟨236, true, (198481/1000000)⟩, ⟨156, true, (29359/200000)⟩, ⟨135, false, (43917/62500)⟩, ⟨123, true, (48621/125000)⟩, ⟨349, true, (385313/1000000)⟩, ⟨134, true, (281063/500000)⟩, ⟨345, true, (18583/62500)⟩, ⟨259, true, (4971/12500)⟩, ⟨125, true, (384889/1000000)⟩, ⟨248, true, (192529/500000)⟩, ⟨249, true, (262671/500000)⟩, ⟨59, true, (342867/1000000)⟩, ⟨14, true, (222651/500000)⟩, ⟨178, true, (239621/1000000)⟩, ⟨256, true, (147813/1000000)⟩, ⟨146, true, (88471/500000)⟩, ⟨46, true, (5927/40000)⟩, ⟨369, true, (69851/500000)⟩, ⟨189, true, (1047/10000)⟩, ⟨139, true, (25921/200000)⟩, ⟨149, true, (23539/250000)⟩, ⟨245, true, (129617/500000)⟩, ⟨356, true, (51747/200000)⟩, ⟨389, true, (108753/1000000)⟩, ⟨138, true, (517/4000)⟩, ⟨235, true, (34859/100000)⟩, ⟨346, true, (377601/1000000)⟩, ⟨289, true, (73687/200000)⟩, ⟨234, true, (48621/125000)⟩, ⟨34, true, (58253/125000)⟩, ⟨359, true, (5499/25000)⟩, ⟨237, true, (25371/125000)⟩, ⟨16, true, (24037/200000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 23, 25, 26, 27, 28, 31, 34, 35, 36, 37, 39, 41, 46, 51, 52, 53, 58, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [49, 2, 33, 75, 82, 22, 71], ⟨246, true, (60519/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [49, 67, 71, 33, 72, 7], ⟨147, true, (156507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [50, 68, 72, 34, 13, 7], ⟨479, true, (128321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [51, 69, 73, 35, 12, 67, 64], ⟨157, true, (217571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 67, 73, 5, 15, 9, 25], ⟨469, true, (97971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 68, 74, 6, 33, 29, 24], ⟨689, true, (71217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 22, 75, 5, 78, 71, 31], ⟨368, true, (103011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 2, 74, 6, 87, 20, 81], ⟨16, true, (6519/50000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (6519/50000)⟩, ⟨368, true, (103011/1000000)⟩, ⟨689, true, (71217/500000)⟩, ⟨469, true, (97971/500000)⟩, ⟨157, true, (217571/1000000)⟩, ⟨479, true, (128321/1000000)⟩, ⟨147, true, (156507/1000000)⟩, ⟨246, true, (60519/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [49, 10, 77, 23, 78, 68, 6], ⟨467, true, (2609/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [47, 64, 66, 69, 39, 86, 85], ⟨37, true, (285611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [48, 65, 67, 70, 39, 36, 82], ⟨237, true, (44841/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [49, 66, 68, 71, 17, 75, 36], ⟨137, true, (13099/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [50, 67, 69, 72, 39, 35, 5], ⟨367, true, (102687/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [51, 68, 70, 73, 18, 44, 37], ⟨379, true, (40199/200000)⟩⟩, ⟨.polynomial 47, [4, 48, 80], ⟨34, true, (95393/200000)⟩⟩, ⟨.polynomial 73, [66, 32, 7], ⟨146, false, (237217/500000)⟩⟩]
def state16 : List Endpoint := [⟨146, false, (237217/500000)⟩, ⟨34, true, (95393/200000)⟩, ⟨379, true, (40199/200000)⟩, ⟨367, true, (102687/500000)⟩, ⟨137, true, (13099/40000)⟩, ⟨237, true, (44841/200000)⟩, ⟨37, true, (285611/1000000)⟩, ⟨467, true, (2609/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [91, 8, 18], ⟨15, true, (14807/40000)⟩⟩, ⟨.polynomial 0, [66, 92, 9], ⟨156, false, (43661/100000)⟩⟩, ⟨.polynomial 1, [7, 88, 84], ⟨234, true, (82041/200000)⟩⟩, ⟨.polynomial 50, [20, 86, 37], ⟨239, true, (431183/1000000)⟩⟩, ⟨.polynomial 51, [19, 87, 15], ⟨249, true, (265509/500000)⟩⟩, ⟨.polynomial 74, [36, 90, 23], ⟨125, true, (48451/125000)⟩⟩, ⟨.polynomial 54, [22, 89, 16], ⟨289, true, (423277/1000000)⟩⟩, ⟨.polynomial 55, [89, 11, 21], ⟨134, true, (288491/500000)⟩⟩]
def state17 : List Endpoint := [⟨134, true, (288491/500000)⟩, ⟨289, true, (423277/1000000)⟩, ⟨125, true, (48451/125000)⟩, ⟨249, true, (265509/500000)⟩, ⟨239, true, (431183/1000000)⟩, ⟨234, true, (82041/200000)⟩, ⟨156, false, (43661/100000)⟩, ⟨15, true, (14807/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [90, 11, 15], ⟨346, true, (201367/500000)⟩⟩, ⟨.polynomial 57, [91, 11, 22], ⟨349, true, (105579/250000)⟩⟩, ⟨.polynomial 75, [24, 83, 40], ⟨148, true, (61141/125000)⟩⟩, ⟨.polynomial 3, [8, 91, 31, 34, 66], ⟨235, true, (94959/250000)⟩⟩, ⟨.polynomial 58, [32, 90, 100, 16, 63], ⟨138, true, (14057/100000)⟩⟩, ⟨.polynomial 59, [101, 15, 9, 91, 64], ⟨389, true, (124037/1000000)⟩⟩, ⟨.polynomial 5, [37, 93, 5, 94, 69], ⟨356, true, (137461/500000)⟩⟩, ⟨.polynomial 60, [101, 5, 10, 97, 79], ⟨479, true, (26867/200000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (26867/200000)⟩, ⟨356, true, (137461/500000)⟩, ⟨389, true, (124037/1000000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (94959/250000)⟩, ⟨148, true, (61141/125000)⟩, ⟨349, true, (105579/250000)⟩, ⟨346, true, (201367/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨479, true, (26867/200000)⟩, ⟨356, true, (137461/500000)⟩, ⟨389, true, (124037/1000000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (94959/250000)⟩, ⟨148, true, (61141/125000)⟩, ⟨349, true, (105579/250000)⟩, ⟨346, true, (201367/500000)⟩, ⟨134, true, (288491/500000)⟩, ⟨289, true, (423277/1000000)⟩, ⟨125, true, (48451/125000)⟩, ⟨249, true, (265509/500000)⟩, ⟨239, true, (431183/1000000)⟩, ⟨234, true, (82041/200000)⟩, ⟨156, false, (43661/100000)⟩, ⟨15, true, (14807/40000)⟩, ⟨146, false, (237217/500000)⟩, ⟨34, true, (95393/200000)⟩, ⟨379, true, (40199/200000)⟩, ⟨137, true, (13099/40000)⟩, ⟨237, true, (44841/200000)⟩, ⟨16, true, (6519/50000)⟩, ⟨157, true, (217571/1000000)⟩, ⟨246, true, (60519/250000)⟩, ⟨268, true, (187843/1000000)⟩, ⟨135, false, (43917/62500)⟩, ⟨123, true, (48621/125000)⟩, ⟨345, true, (18583/62500)⟩, ⟨259, true, (4971/12500)⟩, ⟨248, true, (192529/500000)⟩, ⟨59, true, (342867/1000000)⟩, ⟨178, true, (239621/1000000)⟩, ⟨46, true, (5927/40000)⟩, ⟨139, true, (25921/200000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 28, 31, 32, 35, 36, 39, 40, 42, 44, 46, 49, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [71, 59, 29, 61, 37], ⟨245, true, (26641/100000)⟩⟩, ⟨.polynomial 61, [16, 64, 22, 65, 53], ⟨156, true, (156797/1000000)⟩⟩, ⟨.polynomial 63, [10, 58, 35, 63, 27], ⟨149, true, (12393/125000)⟩⟩, ⟨.polynomial 12, [67, 56, 66, 59, 17], ⟨139, true, (132631/1000000)⟩⟩, ⟨.polynomial 64, [9, 57, 1, 58, 20], ⟨189, true, (57657/500000)⟩⟩, ⟨.polynomial 76, [17, 63, 33, 11, 47], ⟨359, true, (118681/500000)⟩⟩, ⟨.polynomial 15, [69, 36, 59, 83, 2, 81, 55], ⟨369, true, (141639/1000000)⟩⟩, ⟨.polynomial 65, [20, 28, 15, 86, 33, 39, 50], ⟨36, true, (37599/200000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (37599/200000)⟩, ⟨369, true, (141639/1000000)⟩, ⟨359, true, (118681/500000)⟩, ⟨189, true, (57657/500000)⟩, ⟨139, true, (132631/1000000)⟩, ⟨149, true, (12393/125000)⟩, ⟨156, true, (156797/1000000)⟩, ⟨245, true, (26641/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 66, [35, 29, 69, 0, 16, 83, 33], ⟨46, true, (5143/31250)⟩⟩, ⟨.polynomial 68, [17, 76, 72, 20, 16, 77, 54], ⟨146, true, (186587/1000000)⟩⟩, ⟨.polynomial 20, [91, 73, 85, 36, 89, 74, 62], ⟨256, true, (76959/500000)⟩⟩, ⟨.polynomial 22, [34, 7, 78, 19, 22, 74, 57], ⟨469, true, (204777/1000000)⟩⟩, ⟨.polynomial 23, [1, 8, 79, 76, 40, 75, 58], ⟨569, true, (32321/200000)⟩⟩, ⟨.polynomial 77, [77, 83, 23, 79, 39, 73, 60], ⟨147, true, (161331/1000000)⟩⟩, ⟨.polynomial 69, [22, 69, 17, 74, 79, 36, 51], ⟨357, true, (23099/200000)⟩⟩, ⟨.polynomial 78, [80, 84, 44, 78, 87, 5, 63], ⟨168, true, (11707/125000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (11707/125000)⟩, ⟨357, true, (23099/200000)⟩, ⟨147, true, (161331/1000000)⟩, ⟨569, true, (32321/200000)⟩, ⟨469, true, (204777/1000000)⟩, ⟨256, true, (76959/500000)⟩, ⟨146, true, (186587/1000000)⟩, ⟨46, true, (5143/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [29, 47, 87, 78, 42, 73, 55], ⟨278, true, (211619/1000000)⟩⟩, ⟨.polynomial 79, [75, 0, 45, 74, 28, 72, 61], ⟨789, true, (3207/20000)⟩⟩, ⟨.polynomial 30, [79, 80, 82, 75, 26, 73, 58], ⟨178, true, (60811/250000)⟩⟩, ⟨.polynomial 32, [10, 40, 9], ⟨14, true, (481543/1000000)⟩⟩, ⟨.polynomial 80, [11, 93, 8], ⟨49, true, (462353/1000000)⟩⟩, ⟨.polynomial 71, [96, 42, 19], ⟨15, true, (380177/1000000)⟩⟩, ⟨.polynomial 35, [45, 89, 10], ⟨249, true, (539853/1000000)⟩⟩, ⟨.polynomial 36, [93, 6, 80], ⟨248, true, (397619/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (397619/1000000)⟩, ⟨249, true, (539853/1000000)⟩, ⟨15, true, (380177/1000000)⟩, ⟨49, true, (462353/1000000)⟩, ⟨14, true, (481543/1000000)⟩, ⟨178, true, (60811/250000)⟩, ⟨789, true, (3207/20000)⟩, ⟨278, true, (211619/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [13, 93, 22], ⟨125, true, (80743/200000)⟩⟩, ⟨.polynomial 38, [14, 92, 12], ⟨259, true, (408523/1000000)⟩⟩, ⟨.polynomial 39, [95, 50, 10], ⟨128, true, (374499/1000000)⟩⟩, ⟨.polynomial 41, [93, 12, 87], ⟨345, true, (60299/200000)⟩⟩, ⟨.polynomial 72, [94, 47, 14], ⟨134, true, (290903/500000)⟩⟩, ⟨.polynomial 42, [95, 47, 29], ⟨349, true, (42833/100000)⟩⟩, ⟨.polynomial 43, [16, 87, 11], ⟨148, true, (19903/40000)⟩⟩, ⟨.polynomial 44, [44], ⟨123, true, (82041/200000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (82041/200000)⟩, ⟨148, true, (19903/40000)⟩, ⟨349, true, (42833/100000)⟩, ⟨134, true, (290903/500000)⟩, ⟨345, true, (60299/200000)⟩, ⟨128, true, (374499/1000000)⟩, ⟨259, true, (408523/1000000)⟩, ⟨125, true, (80743/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨123, true, (82041/200000)⟩, ⟨148, true, (19903/40000)⟩, ⟨349, true, (42833/100000)⟩, ⟨134, true, (290903/500000)⟩, ⟨345, true, (60299/200000)⟩, ⟨128, true, (374499/1000000)⟩, ⟨259, true, (408523/1000000)⟩, ⟨125, true, (80743/200000)⟩, ⟨248, true, (397619/1000000)⟩, ⟨249, true, (539853/1000000)⟩, ⟨15, true, (380177/1000000)⟩, ⟨49, true, (462353/1000000)⟩, ⟨14, true, (481543/1000000)⟩, ⟨178, true, (60811/250000)⟩, ⟨789, true, (3207/20000)⟩, ⟨168, true, (11707/125000)⟩, ⟨147, true, (161331/1000000)⟩, ⟨256, true, (76959/500000)⟩, ⟨146, true, (186587/1000000)⟩, ⟨46, true, (5143/31250)⟩, ⟨36, true, (37599/200000)⟩, ⟨369, true, (141639/1000000)⟩, ⟨359, true, (118681/500000)⟩, ⟨189, true, (57657/500000)⟩, ⟨149, true, (12393/125000)⟩, ⟨245, true, (26641/100000)⟩, ⟨356, true, (137461/500000)⟩, ⟨389, true, (124037/1000000)⟩, ⟨138, true, (14057/100000)⟩, ⟨235, true, (94959/250000)⟩, ⟨346, true, (201367/500000)⟩, ⟨289, true, (423277/1000000)⟩, ⟨234, true, (82041/200000)⟩, ⟨34, true, (95393/200000)⟩, ⟨237, true, (44841/200000)⟩, ⟨16, true, (6519/50000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 39, 41, 45, 49, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [4], ⟨135, false, (139701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [54, 64, 36, 21, 12, 3, 25], ⟨469, true, (107677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [55, 65, 37, 22, 12, 66], ⟨156, true, (158207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [55, 21, 38, 22, 86, 35, 3], ⟨236, true, (217253/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [56, 22, 39, 23, 82, 12, 9], ⟨268, true, (20727/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 2, 40, 80, 87, 30, 76], ⟨246, true, (15301/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [55, 72, 76, 40, 15, 8], ⟨479, true, (136427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [56, 73, 77, 41, 14, 71, 68], ⟨157, true, (220223/1000000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (220223/1000000)⟩, ⟨479, true, (136427/1000000)⟩, ⟨246, true, (15301/62500)⟩, ⟨268, true, (20727/100000)⟩, ⟨236, true, (217253/1000000)⟩, ⟨156, true, (158207/1000000)⟩, ⟨469, true, (107677/500000)⟩, ⟨135, false, (139701/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [57, 74, 78, 42, 14, 30, 66], ⟨579, true, (157803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 72, 78, 5, 40, 36, 32], ⟨689, true, (79969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 28, 79, 4, 82, 75, 38], ⟨368, true, (53143/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [55, 9, 78, 5, 91, 23, 85], ⟨16, true, (67113/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 9, 81, 29, 82, 72, 28], ⟨467, true, (105727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [53, 68, 70, 73, 46, 90, 89], ⟨37, true, (144107/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [54, 69, 71, 74, 46, 43, 86], ⟨237, true, (23669/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [55, 70, 72, 75, 18, 79, 43], ⟨137, true, (338091/1000000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (338091/1000000)⟩, ⟨237, true, (23669/100000)⟩, ⟨37, true, (144107/500000)⟩, ⟨467, true, (105727/1000000)⟩, ⟨16, true, (67113/500000)⟩, ⟨368, true, (53143/500000)⟩, ⟨689, true, (79969/500000)⟩, ⟨579, true, (157803/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [56, 71, 73, 76, 46, 42, 5], ⟨367, true, (5423/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [57, 72, 74, 77, 19, 39, 44], ⟨379, true, (11169/50000)⟩⟩, ⟨.polynomial 47, [4, 54, 84], ⟨34, true, (29973/62500)⟩⟩, ⟨.polynomial 48, [39, 7, 82], ⟨13, true, (415221/1000000)⟩⟩, ⟨.polynomial 73, [39, 8, 38], ⟨14, true, (485389/1000000)⟩⟩, ⟨.polynomial 73, [73, 40, 9], ⟨146, false, (454187/1000000)⟩⟩, ⟨.polynomial 81, [41, 95, 20], ⟨49, true, (47293/100000)⟩⟩, ⟨.polynomial 0, [98, 11, 20], ⟨15, true, (385433/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (385433/1000000)⟩, ⟨49, true, (47293/100000)⟩, ⟨146, false, (454187/1000000)⟩, ⟨14, true, (485389/1000000)⟩, ⟨13, true, (415221/1000000)⟩, ⟨34, true, (29973/62500)⟩, ⟨379, true, (11169/50000)⟩, ⟨367, true, (5423/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [9, 94, 90], ⟨234, true, (42269/100000)⟩⟩, ⟨.polynomial 50, [21, 92, 46], ⟨239, true, (112973/250000)⟩⟩, ⟨.polynomial 51, [20, 93, 24], ⟨249, true, (55317/100000)⟩⟩, ⟨.polynomial 74, [44, 96, 24], ⟨125, true, (3241/8000)⟩⟩, ⟨.polynomial 54, [23, 95, 18], ⟨289, true, (28763/62500)⟩⟩, ⟨.polynomial 55, [95, 13, 45], ⟨134, true, (296211/500000)⟩⟩, ⟨.polynomial 56, [96, 13, 17], ⟨346, true, (415647/1000000)⟩⟩, ⟨.polynomial 57, [97, 13, 24], ⟨349, true, (452807/1000000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (452807/1000000)⟩, ⟨346, true, (415647/1000000)⟩, ⟨134, true, (296211/500000)⟩, ⟨289, true, (28763/62500)⟩, ⟨125, true, (3241/8000)⟩, ⟨249, true, (55317/100000)⟩, ⟨239, true, (112973/250000)⟩, ⟨234, true, (42269/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨349, true, (452807/1000000)⟩, ⟨346, true, (415647/1000000)⟩, ⟨134, true, (296211/500000)⟩, ⟨289, true, (28763/62500)⟩, ⟨125, true, (3241/8000)⟩, ⟨249, true, (55317/100000)⟩, ⟨239, true, (112973/250000)⟩, ⟨234, true, (42269/100000)⟩, ⟨15, true, (385433/1000000)⟩, ⟨49, true, (47293/100000)⟩, ⟨146, false, (454187/1000000)⟩, ⟨14, true, (485389/1000000)⟩, ⟨13, true, (415221/1000000)⟩, ⟨34, true, (29973/62500)⟩, ⟨379, true, (11169/50000)⟩, ⟨137, true, (338091/1000000)⟩, ⟨237, true, (23669/100000)⟩, ⟨16, true, (67113/500000)⟩, ⟨579, true, (157803/1000000)⟩, ⟨157, true, (220223/1000000)⟩, ⟨479, true, (136427/1000000)⟩, ⟨246, true, (15301/62500)⟩, ⟨268, true, (20727/100000)⟩, ⟨469, true, (107677/500000)⟩, ⟨135, false, (139701/200000)⟩, ⟨123, true, (82041/200000)⟩, ⟨148, true, (19903/40000)⟩, ⟨345, true, (60299/200000)⟩, ⟨259, true, (408523/1000000)⟩, ⟨248, true, (397619/1000000)⟩, ⟨178, true, (60811/250000)⟩, ⟨789, true, (3207/20000)⟩, ⟨168, true, (11707/125000)⟩, ⟨46, true, (5143/31250)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 23, 24, 25, 26, 27, 30, 31, 32, 33, 36, 38, 40, 45, 46, 47, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 82, [55, 20, 31], ⟨489, true, (389777/1000000)⟩⟩, ⟨.polynomial 3, [8, 63, 26, 28, 40], ⟨235, true, (79307/200000)⟩⟩, ⟨.polynomial 58, [27, 62, 71, 17, 37], ⟨138, true, (7341/50000)⟩⟩, ⟨.polynomial 59, [72, 17, 9, 63, 38], ⟨389, true, (33123/250000)⟩⟩, ⟨.polynomial 5, [31, 65, 5, 66, 43], ⟨356, true, (8849/31250)⟩⟩, ⟨.polynomial 60, [72, 5, 10, 69, 52], ⟨479, true, (141753/1000000)⟩⟩, ⟨.polynomial 83, [35, 62, 11, 63, 42], ⟨245, true, (68641/250000)⟩⟩, ⟨.polynomial 61, [15, 68, 24, 69, 58], ⟨156, true, (81017/500000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (81017/500000)⟩, ⟨245, true, (68641/250000)⟩, ⟨479, true, (141753/1000000)⟩, ⟨356, true, (8849/31250)⟩, ⟨389, true, (33123/250000)⟩, ⟨138, true, (7341/50000)⟩, ⟨235, true, (79307/200000)⟩, ⟨489, true, (389777/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [20, 62, 79, 70, 56], ⟨139, true, (26629/200000)⟩⟩, ⟨.polynomial 63, [11, 63, 0, 68, 33], ⟨149, true, (102417/1000000)⟩⟩, ⟨.polynomial 84, [12, 62, 71, 0, 20], ⟨139, true, (35569/250000)⟩⟩, ⟨.polynomial 64, [37, 63, 1, 43, 21], ⟨189, true, (123003/1000000)⟩⟩, ⟨.polynomial 76, [18, 68, 40, 12, 54], ⟨359, true, (51799/200000)⟩⟩, ⟨.polynomial 85, [41, 12, 16, 69, 55], ⟨589, true, (461/2000)⟩⟩, ⟨.polynomial 86, [75, 23, 66, 27, 3, 47, 64], ⟨369, true, (148737/1000000)⟩⟩, ⟨.polynomial 65, [22, 32, 17, 91, 40, 48, 58], ⟨36, true, (204611/1000000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (204611/1000000)⟩, ⟨369, true, (148737/1000000)⟩, ⟨589, true, (461/2000)⟩, ⟨359, true, (51799/200000)⟩, ⟨189, true, (123003/1000000)⟩, ⟨139, true, (35569/250000)⟩, ⟨149, true, (102417/1000000)⟩, ⟨139, true, (26629/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [43, 33, 75, 0, 18, 88, 40], ⟨46, true, (17299/100000)⟩⟩, ⟨.polynomial 87, [28, 82, 7, 93, 88, 38, 66], ⟨126, true, (23427/250000)⟩⟩, ⟨.polynomial 68, [20, 83, 79, 23, 19, 84, 62], ⟨146, true, (7713/40000)⟩⟩, ⟨.polynomial 88, [72, 19, 5, 83, 37, 82, 59], ⟨789, true, (33263/200000)⟩⟩, ⟨.polynomial 20, [98, 81, 92, 45, 96, 82, 71], ⟨256, true, (156911/1000000)⟩⟩, ⟨.polynomial 23, [0, 10, 86, 83, 49, 82, 66], ⟨569, true, (166027/1000000)⟩⟩, ⟨.polynomial 77, [84, 89, 26, 86, 47, 80, 68], ⟨147, true, (83059/500000)⟩⟩, ⟨.polynomial 69, [25, 76, 20, 81, 86, 42, 60], ⟨357, true, (118501/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (118501/1000000)⟩, ⟨147, true, (83059/500000)⟩, ⟨569, true, (166027/1000000)⟩, ⟨256, true, (156911/1000000)⟩, ⟨789, true, (33263/200000)⟩, ⟨146, true, (7713/40000)⟩, ⟨126, true, (23427/250000)⟩, ⟨46, true, (17299/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [87, 6, 53, 85, 93, 5, 71], ⟨168, true, (24101/250000)⟩⟩, ⟨.polynomial 70, [32, 55, 93, 85, 50, 80, 64], ⟨278, true, (219033/1000000)⟩⟩, ⟨.polynomial 30, [85, 86, 88, 81, 28, 79, 66], ⟨178, true, (246297/1000000)⟩⟩, ⟨.polynomial 32, [10, 44, 8], ⟨14, true, (500041/1000000)⟩⟩, ⟨.polynomial 80, [11, 98, 51], ⟨49, true, (7521/15625)⟩⟩, ⟨.polynomial 71, [101, 46, 21], ⟨15, true, (19463/50000)⟩⟩, ⟨.polynomial 36, [97, 4, 85], ⟨248, true, (405033/1000000)⟩⟩, ⟨.polynomial 37, [10, 13, 23], ⟨125, true, (412653/1000000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (412653/1000000)⟩, ⟨248, true, (405033/1000000)⟩, ⟨15, true, (19463/50000)⟩, ⟨49, true, (7521/15625)⟩, ⟨14, true, (500041/1000000)⟩, ⟨178, true, (246297/1000000)⟩, ⟨278, true, (219033/1000000)⟩, ⟨168, true, (24101/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [11, 97, 10], ⟨259, true, (207969/500000)⟩⟩, ⟨.polynomial 39, [15, 55, 8], ⟨128, true, (198691/500000)⟩⟩, ⟨.polynomial 41, [98, 10, 92], ⟨345, true, (304501/1000000)⟩⟩, ⟨.polynomial 72, [99, 50, 12], ⟨134, true, (597209/1000000)⟩⟩, ⟨.polynomial 42, [100, 50, 30], ⟨349, true, (458133/1000000)⟩⟩, ⟨.polynomial 43, [14, 92, 10], ⟨148, true, (101083/200000)⟩⟩, ⟨.polynomial 44, [45], ⟨123, true, (42269/100000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (695499/1000000)⟩⟩]
def state31 : List Endpoint := [⟨135, false, (695499/1000000)⟩, ⟨123, true, (42269/100000)⟩, ⟨148, true, (101083/200000)⟩, ⟨349, true, (458133/1000000)⟩, ⟨134, true, (597209/1000000)⟩, ⟨345, true, (304501/1000000)⟩, ⟨128, true, (198691/500000)⟩, ⟨259, true, (207969/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨135, false, (695499/1000000)⟩, ⟨123, true, (42269/100000)⟩, ⟨148, true, (101083/200000)⟩, ⟨349, true, (458133/1000000)⟩, ⟨134, true, (597209/1000000)⟩, ⟨345, true, (304501/1000000)⟩, ⟨128, true, (198691/500000)⟩, ⟨259, true, (207969/500000)⟩, ⟨125, true, (412653/1000000)⟩, ⟨248, true, (405033/1000000)⟩, ⟨15, true, (19463/50000)⟩, ⟨49, true, (7521/15625)⟩, ⟨14, true, (500041/1000000)⟩, ⟨178, true, (246297/1000000)⟩, ⟨168, true, (24101/250000)⟩, ⟨147, true, (83059/500000)⟩, ⟨256, true, (156911/1000000)⟩, ⟨789, true, (33263/200000)⟩, ⟨146, true, (7713/40000)⟩, ⟨126, true, (23427/250000)⟩, ⟨46, true, (17299/100000)⟩, ⟨36, true, (204611/1000000)⟩, ⟨369, true, (148737/1000000)⟩, ⟨359, true, (51799/200000)⟩, ⟨189, true, (123003/1000000)⟩, ⟨139, true, (35569/250000)⟩, ⟨149, true, (102417/1000000)⟩, ⟨245, true, (68641/250000)⟩, ⟨356, true, (8849/31250)⟩, ⟨389, true, (33123/250000)⟩, ⟨138, true, (7341/50000)⟩, ⟨235, true, (79307/200000)⟩, ⟨346, true, (415647/1000000)⟩, ⟨289, true, (28763/62500)⟩, ⟨249, true, (55317/100000)⟩, ⟨234, true, (42269/100000)⟩, ⟨34, true, (29973/62500)⟩, ⟨237, true, (23669/100000)⟩, ⟨16, true, (67113/500000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 35, 36, 37, 38, 41, 43, 45, 47, 53, 56, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 66, 38, 21, 11, 3, 26], ⟨469, true, (57039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [57, 67, 39, 22, 11, 68], ⟨156, true, (162573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [57, 20, 40, 22, 87, 37, 3], ⟨236, true, (28439/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [58, 21, 41, 23, 83, 12, 9], ⟨268, true, (4371/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 2, 42, 81, 88, 31, 77], ⟨246, true, (123507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [57, 74, 77, 42, 39, 8], ⟨479, true, (17813/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [58, 75, 78, 43, 14, 73, 70], ⟨157, true, (221483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [59, 76, 79, 44, 14, 30, 68], ⟨579, true, (20237/125000)⟩⟩]
def state32 : List Endpoint := [⟨579, true, (20237/125000)⟩, ⟨157, true, (221483/1000000)⟩, ⟨479, true, (17813/125000)⟩, ⟨246, true, (123507/500000)⟩, ⟨268, true, (4371/20000)⟩, ⟨236, true, (28439/125000)⟩, ⟨156, true, (162573/1000000)⟩, ⟨469, true, (57039/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [58, 74, 27, 5, 41, 37, 32], ⟨689, true, (85933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 27, 28, 4, 83, 77, 39], ⟨368, true, (108167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [57, 9, 80, 5, 92, 22, 86], ⟨16, true, (34047/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [57, 9, 30, 27, 83, 74, 26], ⟨467, true, (26721/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [55, 70, 72, 75, 48, 91, 90], ⟨37, true, (288833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [56, 71, 73, 76, 48, 44, 87], ⟨237, true, (15227/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [57, 72, 74, 77, 18, 81, 44], ⟨137, true, (43129/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [58, 73, 75, 78, 47, 43, 5], ⟨367, true, (11147/50000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (11147/50000)⟩, ⟨137, true, (43129/125000)⟩, ⟨237, true, (15227/62500)⟩, ⟨37, true, (288833/1000000)⟩, ⟨467, true, (26721/250000)⟩, ⟨16, true, (34047/250000)⟩, ⟨368, true, (108167/1000000)⟩, ⟨689, true, (85933/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [59, 74, 76, 79, 19, 39, 45], ⟨379, true, (15003/62500)⟩⟩, ⟨.polynomial 47, [4, 56, 86], ⟨34, true, (480187/1000000)⟩⟩, ⟨.polynomial 48, [39, 7, 84], ⟨13, true, (433799/1000000)⟩⟩, ⟨.polynomial 73, [39, 8, 37], ⟨14, true, (502003/1000000)⟩⟩, ⟨.polynomial 73, [75, 40, 9], ⟨146, false, (443811/1000000)⟩⟩, ⟨.polynomial 81, [41, 96, 20], ⟨49, true, (247073/500000)⟩⟩, ⟨.polynomial 0, [99, 11, 20], ⟨15, true, (391761/1000000)⟩⟩, ⟨.polynomial 1, [9, 95, 92], ⟨234, true, (6713/15625)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (6713/15625)⟩, ⟨15, true, (391761/1000000)⟩, ⟨49, true, (247073/500000)⟩, ⟨146, false, (443811/1000000)⟩, ⟨14, true, (502003/1000000)⟩, ⟨13, true, (433799/1000000)⟩, ⟨34, true, (480187/1000000)⟩, ⟨379, true, (15003/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [21, 94, 46], ⟨239, true, (469249/1000000)⟩⟩, ⟨.polynomial 51, [20, 95, 24], ⟨249, true, (56817/100000)⟩⟩, ⟨.polynomial 74, [42, 45, 24], ⟨125, true, (51649/125000)⟩⟩, ⟨.polynomial 54, [23, 97, 18], ⟨289, true, (60427/125000)⟩⟩, ⟨.polynomial 55, [97, 13, 43], ⟨134, true, (12083/20000)⟩⟩, ⟨.polynomial 56, [98, 13, 17], ⟨346, true, (52853/125000)⟩⟩, ⟨.polynomial 57, [99, 13, 24], ⟨349, true, (14861/31250)⟩⟩, ⟨.polynomial 82, [91, 25, 48], ⟨489, true, (401819/1000000)⟩⟩]
def state35 : List Endpoint := [⟨489, true, (401819/1000000)⟩, ⟨349, true, (14861/31250)⟩, ⟨346, true, (52853/125000)⟩, ⟨134, true, (12083/20000)⟩, ⟨289, true, (60427/125000)⟩, ⟨125, true, (51649/125000)⟩, ⟨249, true, (56817/100000)⟩, ⟨239, true, (469249/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨489, true, (401819/1000000)⟩, ⟨349, true, (14861/31250)⟩, ⟨346, true, (52853/125000)⟩, ⟨134, true, (12083/20000)⟩, ⟨289, true, (60427/125000)⟩, ⟨125, true, (51649/125000)⟩, ⟨249, true, (56817/100000)⟩, ⟨239, true, (469249/1000000)⟩, ⟨234, true, (6713/15625)⟩, ⟨15, true, (391761/1000000)⟩, ⟨49, true, (247073/500000)⟩, ⟨146, false, (443811/1000000)⟩, ⟨14, true, (502003/1000000)⟩, ⟨13, true, (433799/1000000)⟩, ⟨34, true, (480187/1000000)⟩, ⟨379, true, (15003/62500)⟩, ⟨137, true, (43129/125000)⟩, ⟨237, true, (15227/62500)⟩, ⟨16, true, (34047/250000)⟩, ⟨579, true, (20237/125000)⟩, ⟨157, true, (221483/1000000)⟩, ⟨246, true, (123507/500000)⟩, ⟨268, true, (4371/20000)⟩, ⟨469, true, (57039/250000)⟩, ⟨135, false, (695499/1000000)⟩, ⟨123, true, (42269/100000)⟩, ⟨148, true, (101083/200000)⟩, ⟨345, true, (304501/1000000)⟩, ⟨259, true, (207969/500000)⟩, ⟨248, true, (405033/1000000)⟩, ⟨178, true, (246297/1000000)⟩, ⟨168, true, (24101/250000)⟩, ⟨46, true, (17299/100000)⟩, ⟨139, true, (35569/250000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 24, 25, 27, 28, 31, 32, 33, 34, 37, 39, 41, 45, 46, 52, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 3, [8, 62, 25, 27, 39], ⟨235, true, (16259/40000)⟩⟩, ⟨.polynomial 58, [26, 61, 70, 17, 36], ⟨138, true, (18829/125000)⟩⟩, ⟨.polynomial 59, [71, 17, 9, 62, 37], ⟨389, true, (4349/31250)⟩⟩, ⟨.polynomial 60, [70, 4, 9, 67, 50], ⟨479, true, (2298/15625)⟩⟩, ⟨.polynomial 83, [33, 60, 10, 61, 40], ⟨245, true, (281559/1000000)⟩⟩, ⟨.polynomial 89, [78, 64, 14, 32, 29], ⟨45, true, (265577/1000000)⟩⟩, ⟨.polynomial 61, [15, 67, 24, 68, 57], ⟨156, true, (329/2000)⟩⟩, ⟨.polynomial 63, [10, 61, 40, 66, 31], ⟨149, true, (2121/20000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (2121/20000)⟩, ⟨156, true, (329/2000)⟩, ⟨45, true, (265577/1000000)⟩, ⟨245, true, (281559/1000000)⟩, ⟨479, true, (2298/15625)⟩, ⟨389, true, (4349/31250)⟩, ⟨138, true, (18829/125000)⟩, ⟨235, true, (16259/40000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 84, [11, 60, 69, 0, 19], ⟨139, true, (148821/1000000)⟩⟩, ⟨.polynomial 64, [35, 61, 1, 40, 20], ⟨189, true, (25789/200000)⟩⟩, ⟨.polynomial 76, [17, 66, 38, 11, 52], ⟨359, true, (275461/1000000)⟩⟩, ⟨.polynomial 85, [39, 11, 15, 67, 53], ⟨589, true, (120987/500000)⟩⟩, ⟨.polynomial 86, [73, 22, 64, 26, 3, 44, 62], ⟨369, true, (154527/1000000)⟩⟩, ⟨.polynomial 65, [21, 31, 16, 88, 38, 45, 56], ⟨36, true, (214283/1000000)⟩⟩, ⟨.polynomial 66, [41, 32, 73, 0, 17, 85, 38], ⟨46, true, (89231/500000)⟩⟩, ⟨.polynomial 87, [27, 80, 7, 90, 85, 36, 64], ⟨126, true, (48117/500000)⟩⟩]
def state37 : List Endpoint := [⟨126, true, (48117/500000)⟩, ⟨46, true, (89231/500000)⟩, ⟨36, true, (214283/1000000)⟩, ⟨369, true, (154527/1000000)⟩, ⟨589, true, (120987/500000)⟩, ⟨359, true, (275461/1000000)⟩, ⟨189, true, (25789/200000)⟩, ⟨139, true, (148821/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 68, [19, 81, 77, 22, 18, 82, 60], ⟨146, true, (49253/250000)⟩⟩, ⟨.polynomial 88, [70, 18, 5, 81, 36, 80, 57], ⟨789, true, (173891/1000000)⟩⟩, ⟨.polynomial 20, [95, 79, 89, 43, 93, 80, 69], ⟨256, true, (15867/100000)⟩⟩, ⟨.polynomial 23, [0, 10, 84, 81, 47, 80, 64], ⟨569, true, (6761/40000)⟩⟩, ⟨.polynomial 90, [14, 81, 79, 6, 29, 22, 70], ⟨356, true, (71983/250000)⟩⟩, ⟨.polynomial 77, [83, 88, 26, 85, 46, 79, 67], ⟨147, true, (10541/62500)⟩⟩, ⟨.polynomial 69, [25, 75, 20, 80, 85, 42, 59], ⟨357, true, (1884/15625)⟩⟩, ⟨.polynomial 78, [86, 7, 52, 84, 92, 6, 70], ⟨168, true, (19679/200000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (19679/200000)⟩, ⟨357, true, (1884/15625)⟩, ⟨147, true, (10541/62500)⟩, ⟨356, true, (71983/250000)⟩, ⟨569, true, (6761/40000)⟩, ⟨256, true, (15867/100000)⟩, ⟨789, true, (173891/1000000)⟩, ⟨146, true, (49253/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 91, [103, 76, 37, 89, 100, 11, 69], ⟨69, true, (48003/500000)⟩⟩, ⟨.polynomial 70, [33, 55, 93, 85, 50, 80, 64], ⟨278, true, (223781/1000000)⟩⟩, ⟨.polynomial 30, [85, 86, 88, 81, 29, 79, 66], ⟨178, true, (31077/125000)⟩⟩, ⟨.polynomial 32, [12, 45, 10], ⟨14, true, (255831/500000)⟩⟩, ⟨.polynomial 80, [13, 3, 51], ⟨49, true, (15707/31250)⟩⟩, ⟨.polynomial 71, [100, 47, 22], ⟨15, true, (49211/125000)⟩⟩, ⟨.polynomial 36, [97, 4, 85], ⟨248, true, (409781/1000000)⟩⟩, ⟨.polynomial 37, [12, 15, 24], ⟨125, true, (104851/250000)⟩⟩]
def state39 : List Endpoint := [⟨125, true, (104851/250000)⟩, ⟨248, true, (409781/1000000)⟩, ⟨15, true, (49211/125000)⟩, ⟨49, true, (15707/31250)⟩, ⟨14, true, (255831/500000)⟩, ⟨178, true, (31077/125000)⟩, ⟨278, true, (223781/1000000)⟩, ⟨69, true, (48003/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [13, 97, 12], ⟨259, true, (84139/200000)⟩⟩, ⟨.polynomial 39, [17, 55, 9], ⟨128, true, (413179/1000000)⟩⟩, ⟨.polynomial 41, [98, 11, 92], ⟨345, true, (19161/62500)⟩⟩, ⟨.polynomial 72, [99, 51, 13], ⟨134, true, (18959/31250)⟩⟩, ⟨.polynomial 42, [100, 51, 32], ⟨349, true, (12003/25000)⟩⟩, ⟨.polynomial 43, [15, 92, 10], ⟨148, true, (7973/15625)⟩⟩, ⟨.polynomial 44, [46], ⟨123, true, (6713/15625)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (43339/62500)⟩⟩]
def state40 : List Endpoint := [⟨135, false, (43339/62500)⟩, ⟨123, true, (6713/15625)⟩, ⟨148, true, (7973/15625)⟩, ⟨349, true, (12003/25000)⟩, ⟨134, true, (18959/31250)⟩, ⟨345, true, (19161/62500)⟩, ⟨128, true, (413179/1000000)⟩, ⟨259, true, (84139/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨135, false, (43339/62500)⟩, ⟨123, true, (6713/15625)⟩, ⟨148, true, (7973/15625)⟩, ⟨349, true, (12003/25000)⟩, ⟨134, true, (18959/31250)⟩, ⟨345, true, (19161/62500)⟩, ⟨128, true, (413179/1000000)⟩, ⟨259, true, (84139/200000)⟩, ⟨125, true, (104851/250000)⟩, ⟨248, true, (409781/1000000)⟩, ⟨15, true, (49211/125000)⟩, ⟨49, true, (15707/31250)⟩, ⟨14, true, (255831/500000)⟩, ⟨178, true, (31077/125000)⟩, ⟨69, true, (48003/500000)⟩, ⟨168, true, (19679/200000)⟩, ⟨147, true, (10541/62500)⟩, ⟨356, true, (71983/250000)⟩, ⟨256, true, (15867/100000)⟩, ⟨789, true, (173891/1000000)⟩, ⟨126, true, (48117/500000)⟩, ⟨46, true, (89231/500000)⟩, ⟨36, true, (214283/1000000)⟩, ⟨369, true, (154527/1000000)⟩, ⟨359, true, (275461/1000000)⟩, ⟨189, true, (25789/200000)⟩, ⟨139, true, (148821/1000000)⟩, ⟨149, true, (2121/20000)⟩, ⟨245, true, (281559/1000000)⟩, ⟨389, true, (4349/31250)⟩, ⟨138, true, (18829/125000)⟩, ⟨235, true, (16259/40000)⟩, ⟨346, true, (52853/125000)⟩, ⟨289, true, (60427/125000)⟩, ⟨249, true, (56817/100000)⟩, ⟨234, true, (6713/15625)⟩, ⟨34, true, (480187/1000000)⟩, ⟨237, true, (15227/62500)⟩, ⟨16, true, (34047/250000)⟩, ⟨47, true, (49177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 35, 37, 38, 39, 42, 44, 46, 48, 54, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [56, 66, 38, 22, 12, 4], ⟨146, true, (24661/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 67, 39, 23, 12, 4, 28], ⟨469, true, (2989/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [58, 68, 40, 24, 12, 69], ⟨156, true, (41193/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [58, 2, 41, 24, 87, 38, 4], ⟨236, true, (233667/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [59, 3, 42, 25, 83, 13, 10], ⟨268, true, (113089/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 2, 43, 81, 88, 33, 78], ⟨246, true, (124379/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [58, 75, 78, 43, 40, 9], ⟨479, true, (29543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [59, 76, 79, 44, 15, 74, 71], ⟨157, true, (111217/500000)⟩⟩]
def state41 : List Endpoint := [⟨157, true, (111217/500000)⟩, ⟨479, true, (29543/200000)⟩, ⟨246, true, (124379/500000)⟩, ⟨268, true, (113089/500000)⟩, ⟨236, true, (233667/1000000)⟩, ⟨156, true, (41193/250000)⟩, ⟨469, true, (2989/12500)⟩, ⟨146, true, (24661/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [60, 77, 80, 45, 15, 32, 69], ⟨579, true, (82443/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 75, 29, 5, 42, 38, 34], ⟨689, true, (5637/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 9, 30, 4, 84, 78, 40], ⟨368, true, (27339/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 9, 81, 5, 92, 23, 86], ⟨16, true, (137421/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 9, 32, 30, 84, 75, 28], ⟨467, true, (107527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [56, 71, 73, 76, 49, 91, 90], ⟨37, true, (14449/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [57, 72, 74, 77, 49, 45, 88], ⟨237, true, (7739/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [58, 73, 75, 78, 19, 82, 45], ⟨137, true, (69857/200000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (69857/200000)⟩, ⟨237, true, (7739/31250)⟩, ⟨37, true, (14449/50000)⟩, ⟨467, true, (107527/1000000)⟩, ⟨16, true, (137421/1000000)⟩, ⟨368, true, (27339/250000)⟩, ⟨689, true, (5637/31250)⟩, ⟨579, true, (82443/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [59, 74, 76, 79, 48, 33, 5], ⟨367, true, (56601/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [60, 75, 77, 80, 20, 41, 46], ⟨379, true, (50539/200000)⟩⟩, ⟨.polynomial 47, [4, 57, 87], ⟨34, true, (240167/500000)⟩⟩, ⟨.polynomial 48, [41, 7, 85], ⟨13, true, (13897/31250)⟩⟩, ⟨.polynomial 73, [41, 8, 19], ⟨14, true, (513171/1000000)⟩⟩, ⟨.polynomial 73, [76, 42, 9], ⟨146, false, (218553/500000)⟩⟩, ⟨.polynomial 81, [43, 36, 20], ⟨49, true, (128397/250000)⟩⟩, ⟨.polynomial 0, [99, 11, 20], ⟨15, true, (395193/1000000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (395193/1000000)⟩, ⟨49, true, (128397/250000)⟩, ⟨146, false, (218553/500000)⟩, ⟨14, true, (513171/1000000)⟩, ⟨13, true, (13897/31250)⟩, ⟨34, true, (240167/500000)⟩, ⟨379, true, (50539/200000)⟩, ⟨367, true, (56601/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [9, 96, 93], ⟨234, true, (27103/62500)⟩⟩, ⟨.polynomial 50, [21, 95, 48], ⟨239, true, (240597/500000)⟩⟩, ⟨.polynomial 51, [20, 96, 24], ⟨249, true, (290439/500000)⟩⟩, ⟨.polynomial 74, [45, 47, 24], ⟨125, true, (104919/250000)⟩⟩, ⟨.polynomial 54, [23, 98, 18], ⟨289, true, (249781/500000)⟩⟩, ⟨.polynomial 55, [98, 13, 45], ⟨134, true, (610941/1000000)⟩⟩, ⟨.polynomial 56, [99, 13, 17], ⟨346, true, (426931/1000000)⟩⟩, ⟨.polynomial 57, [100, 13, 24], ⟨349, true, (49341/100000)⟩⟩]
def state44 : List Endpoint := [⟨349, true, (49341/100000)⟩, ⟨346, true, (426931/1000000)⟩, ⟨134, true, (610941/1000000)⟩, ⟨289, true, (249781/500000)⟩, ⟨125, true, (104919/250000)⟩, ⟨249, true, (290439/500000)⟩, ⟨239, true, (240597/500000)⟩, ⟨234, true, (27103/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨349, true, (49341/100000)⟩, ⟨346, true, (426931/1000000)⟩, ⟨134, true, (610941/1000000)⟩, ⟨289, true, (249781/500000)⟩, ⟨125, true, (104919/250000)⟩, ⟨249, true, (290439/500000)⟩, ⟨239, true, (240597/500000)⟩, ⟨234, true, (27103/62500)⟩, ⟨15, true, (395193/1000000)⟩, ⟨49, true, (128397/250000)⟩, ⟨146, false, (218553/500000)⟩, ⟨14, true, (513171/1000000)⟩, ⟨13, true, (13897/31250)⟩, ⟨34, true, (240167/500000)⟩, ⟨379, true, (50539/200000)⟩, ⟨137, true, (69857/200000)⟩, ⟨237, true, (7739/31250)⟩, ⟨37, true, (14449/50000)⟩, ⟨16, true, (137421/1000000)⟩, ⟨579, true, (82443/500000)⟩, ⟨157, true, (111217/500000)⟩, ⟨479, true, (29543/200000)⟩, ⟨246, true, (124379/500000)⟩, ⟨268, true, (113089/500000)⟩, ⟨469, true, (2989/12500)⟩, ⟨135, false, (43339/62500)⟩, ⟨123, true, (6713/15625)⟩, ⟨148, true, (7973/15625)⟩, ⟨345, true, (19161/62500)⟩, ⟨259, true, (84139/200000)⟩, ⟨248, true, (409781/1000000)⟩, ⟨178, true, (31077/125000)⟩, ⟨168, true, (19679/200000)⟩, ⟨147, true, (10541/62500)⟩, ⟨789, true, (173891/1000000)⟩, ⟨46, true, (89231/500000)⟩, ⟨139, true, (148821/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 26, 27, 30, 32, 33, 34, 37, 39, 41, 45, 47, 48, 51, 53, 58, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [56, 21, 34], ⟨489, true, (207303/500000)⟩⟩, ⟨.polynomial 3, [8, 64, 27, 29, 42], ⟨235, true, (41233/100000)⟩⟩, ⟨.polynomial 58, [28, 63, 72, 17, 39], ⟨138, true, (38207/250000)⟩⟩, ⟨.polynomial 59, [73, 17, 9, 64, 40], ⟨389, true, (143993/1000000)⟩⟩, ⟨.polynomial 60, [72, 4, 9, 69, 52], ⟨479, true, (151379/1000000)⟩⟩, ⟨.polynomial 83, [35, 62, 10, 63, 43], ⟨245, true, (287281/1000000)⟩⟩, ⟨.polynomial 61, [14, 68, 24, 69, 58], ⟨156, true, (165973/1000000)⟩⟩, ⟨.polynomial 63, [9, 62, 43, 67, 32], ⟨149, true, (27111/250000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (27111/250000)⟩, ⟨156, true, (165973/1000000)⟩, ⟨245, true, (287281/1000000)⟩, ⟨479, true, (151379/1000000)⟩, ⟨389, true, (143993/1000000)⟩, ⟨138, true, (38207/250000)⟩, ⟨235, true, (41233/100000)⟩, ⟨489, true, (207303/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 84, [10, 61, 70, 0, 18], ⟨139, true, (76529/500000)⟩⟩, ⟨.polynomial 64, [36, 62, 1, 41, 19], ⟨189, true, (66489/500000)⟩⟩, ⟨.polynomial 76, [16, 67, 39, 10, 53], ⟨359, true, (287881/1000000)⟩⟩, ⟨.polynomial 85, [40, 10, 14, 68, 54], ⟨589, true, (126003/500000)⟩⟩, ⟨.polynomial 86, [74, 21, 65, 25, 3, 47, 63], ⟨369, true, (19879/125000)⟩⟩, ⟨.polynomial 65, [20, 31, 15, 89, 39, 48, 57], ⟨36, true, (220289/1000000)⟩⟩, ⟨.polynomial 66, [42, 32, 74, 0, 16, 86, 39], ⟨46, true, (181929/1000000)⟩⟩, ⟨.polynomial 87, [26, 81, 7, 91, 86, 37, 65], ⟨126, true, (24489/250000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (24489/250000)⟩, ⟨46, true, (181929/1000000)⟩, ⟨36, true, (220289/1000000)⟩, ⟨369, true, (19879/125000)⟩, ⟨589, true, (126003/500000)⟩, ⟨359, true, (287881/1000000)⟩, ⟨189, true, (66489/500000)⟩, ⟨139, true, (76529/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [18, 82, 78, 21, 17, 83, 61], ⟨146, true, (24991/125000)⟩⟩, ⟨.polynomial 88, [71, 17, 5, 82, 36, 81, 59], ⟨789, true, (179997/1000000)⟩⟩, ⟨.polynomial 20, [96, 80, 90, 44, 94, 81, 70], ⟨256, true, (4989/31250)⟩⟩, ⟨.polynomial 23, [0, 10, 85, 82, 48, 81, 65], ⟨569, true, (170941/1000000)⟩⟩, ⟨.polynomial 92, [100, 53, 32, 88, 97, 85, 66], ⟨47, true, (49767/500000)⟩⟩, ⟨.polynomial 77, [84, 89, 25, 86, 47, 80, 68], ⟨147, true, (85157/500000)⟩⟩, ⟨.polynomial 69, [24, 76, 19, 81, 86, 42, 61], ⟨357, true, (121803/1000000)⟩⟩, ⟨.polynomial 78, [87, 7, 53, 85, 93, 6, 71], ⟨168, true, (49859/500000)⟩⟩]
def state47 : List Endpoint := [⟨168, true, (49859/500000)⟩, ⟨357, true, (121803/1000000)⟩, ⟨147, true, (85157/500000)⟩, ⟨47, true, (49767/500000)⟩, ⟨569, true, (170941/1000000)⟩, ⟨256, true, (4989/31250)⟩, ⟨789, true, (179997/1000000)⟩, ⟨146, true, (24991/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 93, [103, 77, 35, 90, 101, 48, 68], ⟨69, true, (12281/125000)⟩⟩, ⟨.polynomial 70, [32, 56, 94, 86, 51, 81, 66], ⟨278, true, (226793/1000000)⟩⟩, ⟨.polynomial 30, [86, 87, 89, 82, 28, 80, 68], ⟨178, true, (249959/1000000)⟩⟩, ⟨.polynomial 31, [44, 6, 92], ⟨34, true, (240757/500000)⟩⟩, ⟨.polynomial 32, [13, 46, 11], ⟨14, true, (259639/500000)⟩⟩, ⟨.polynomial 80, [14, 4, 53], ⟨49, true, (519297/1000000)⟩⟩, ⟨.polynomial 71, [102, 48, 23], ⟨15, true, (198197/500000)⟩⟩, ⟨.polynomial 33, [103, 6, 11], ⟨59, true, (362189/1000000)⟩⟩]
def state48 : List Endpoint := [⟨59, true, (362189/1000000)⟩, ⟨15, true, (198197/500000)⟩, ⟨49, true, (519297/1000000)⟩, ⟨14, true, (259639/500000)⟩, ⟨34, true, (240757/500000)⟩, ⟨178, true, (249959/1000000)⟩, ⟨278, true, (226793/1000000)⟩, ⟨69, true, (12281/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨59, true, (362189/1000000)⟩, ⟨15, true, (198197/500000)⟩, ⟨49, true, (519297/1000000)⟩, ⟨14, true, (259639/500000)⟩, ⟨34, true, (240757/500000)⟩, ⟨178, true, (249959/1000000)⟩, ⟨278, true, (226793/1000000)⟩, ⟨69, true, (12281/125000)⟩, ⟨168, true, (49859/500000)⟩, ⟨357, true, (121803/1000000)⟩, ⟨147, true, (85157/500000)⟩, ⟨47, true, (49767/500000)⟩, ⟨569, true, (170941/1000000)⟩, ⟨256, true, (4989/31250)⟩, ⟨789, true, (179997/1000000)⟩, ⟨126, true, (24489/250000)⟩, ⟨46, true, (181929/1000000)⟩, ⟨36, true, (220289/1000000)⟩, ⟨369, true, (19879/125000)⟩, ⟨359, true, (287881/1000000)⟩, ⟨189, true, (66489/500000)⟩, ⟨139, true, (76529/500000)⟩, ⟨149, true, (27111/250000)⟩, ⟨156, true, (165973/1000000)⟩, ⟨245, true, (287281/1000000)⟩, ⟨479, true, (151379/1000000)⟩, ⟨389, true, (143993/1000000)⟩, ⟨138, true, (38207/250000)⟩, ⟨235, true, (41233/100000)⟩, ⟨289, true, (249781/500000)⟩, ⟨249, true, (290439/500000)⟩, ⟨234, true, (27103/62500)⟩, ⟨379, true, (50539/200000)⟩, ⟨137, true, (69857/200000)⟩, ⟨237, true, (7739/31250)⟩, ⟨16, true, (137421/1000000)⟩, ⟨268, true, (113089/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 37, 39, 46, 47, 48, 50, 55, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 36, [66, 6, 55], ⟨248, true, (412793/1000000)⟩⟩, ⟨.polynomial 37, [14, 16, 24], ⟨125, true, (423577/1000000)⟩⟩, ⟨.polynomial 38, [15, 67, 14], ⟨259, true, (423589/1000000)⟩⟩, ⟨.polynomial 39, [18, 39, 11], ⟨128, true, (105963/250000)⟩⟩, ⟨.polynomial 41, [68, 13, 62], ⟨345, true, (307803/1000000)⟩⟩, ⟨.polynomial 72, [69, 38, 15], ⟨134, true, (612599/1000000)⟩⟩, ⟨.polynomial 42, [70, 38, 31], ⟨349, true, (248537/500000)⟩⟩, ⟨.polynomial 43, [17, 62, 12], ⟨148, true, (513273/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (513273/1000000)⟩, ⟨349, true, (248537/500000)⟩, ⟨134, true, (612599/1000000)⟩, ⟨345, true, (307803/1000000)⟩, ⟨128, true, (105963/250000)⟩, ⟨259, true, (423589/1000000)⟩, ⟨125, true, (423577/1000000)⟩, ⟨248, true, (412793/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 44, [39], ⟨123, true, (27103/62500)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (692197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [61, 71, 45, 27, 13, 4], ⟨146, true, (8029/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [62, 72, 46, 28, 13, 4, 33], ⟨469, true, (247257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [63, 73, 47, 29, 13, 74], ⟨156, true, (83071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 74, 48, 30, 13, 32, 67], ⟨569, true, (171509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 3, 49, 30, 92, 45, 5], ⟨236, true, (7421/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [65, 4, 50, 31, 88, 14, 11], ⟨268, true, (231299/1000000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (231299/1000000)⟩, ⟨236, true, (7421/31250)⟩, ⟨569, true, (171509/1000000)⟩, ⟨156, true, (83071/500000)⟩, ⟨469, true, (247257/1000000)⟩, ⟨146, true, (8029/40000)⟩, ⟨135, false, (692197/1000000)⟩, ⟨123, true, (27103/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [64, 3, 51, 86, 93, 40, 83], ⟨246, true, (250151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [64, 81, 83, 51, 47, 10], ⟨479, true, (30379/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [65, 82, 84, 52, 16, 80, 77], ⟨157, true, (111511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [66, 83, 85, 53, 16, 38, 75], ⟨579, true, (41761/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 81, 35, 5, 49, 46, 40], ⟨689, true, (46567/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 9, 86, 4, 96, 24, 90], ⟨16, true, (13823/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [62, 75, 77, 80, 26, 94, 93], ⟨37, true, (18081/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [63, 76, 78, 81, 54, 51, 91], ⟨237, true, (62499/250000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (62499/250000)⟩, ⟨37, true, (18081/62500)⟩, ⟨16, true, (13823/100000)⟩, ⟨689, true, (46567/250000)⟩, ⟨579, true, (41761/250000)⟩, ⟨157, true, (111511/500000)⟩, ⟨479, true, (30379/200000)⟩, ⟨246, true, (250151/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [64, 77, 79, 82, 18, 86, 51], ⟨137, true, (351843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [65, 78, 80, 83, 18, 44, 51], ⟨379, true, (65553/250000)⟩⟩, ⟨.polynomial 47, [3, 37, 90], ⟨34, true, (48183/100000)⟩⟩, ⟨.polynomial 48, [44, 5, 88], ⟨13, true, (451519/1000000)⟩⟩, ⟨.polynomial 73, [44, 6, 17], ⟨14, true, (130221/250000)⟩⟩, ⟨.polynomial 73, [79, 45, 7], ⟨146, false, (43283/100000)⟩⟩, ⟨.polynomial 81, [46, 37, 18], ⟨49, true, (263717/500000)⟩⟩, ⟨.polynomial 0, [101, 9, 18], ⟨15, true, (99343/250000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (99343/250000)⟩, ⟨49, true, (263717/500000)⟩, ⟨146, false, (43283/100000)⟩, ⟨14, true, (130221/250000)⟩, ⟨13, true, (451519/1000000)⟩, ⟨34, true, (48183/100000)⟩, ⟨379, true, (65553/250000)⟩, ⟨137, true, (351843/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨15, true, (99343/250000)⟩, ⟨49, true, (263717/500000)⟩, ⟨146, false, (43283/100000)⟩, ⟨14, true, (130221/250000)⟩, ⟨13, true, (451519/1000000)⟩, ⟨34, true, (48183/100000)⟩, ⟨379, true, (65553/250000)⟩, ⟨137, true, (351843/1000000)⟩, ⟨237, true, (62499/250000)⟩, ⟨37, true, (18081/62500)⟩, ⟨16, true, (13823/100000)⟩, ⟨689, true, (46567/250000)⟩, ⟨579, true, (41761/250000)⟩, ⟨157, true, (111511/500000)⟩, ⟨479, true, (30379/200000)⟩, ⟨246, true, (250151/1000000)⟩, ⟨268, true, (231299/1000000)⟩, ⟨236, true, (7421/31250)⟩, ⟨569, true, (171509/1000000)⟩, ⟨156, true, (83071/500000)⟩, ⟨469, true, (247257/1000000)⟩, ⟨146, true, (8029/40000)⟩, ⟨135, false, (692197/1000000)⟩, ⟨123, true, (27103/62500)⟩, ⟨148, true, (513273/1000000)⟩, ⟨345, true, (307803/1000000)⟩, ⟨248, true, (412793/1000000)⟩, ⟨178, true, (249959/1000000)⟩, ⟨168, true, (49859/500000)⟩, ⟨147, true, (85157/500000)⟩, ⟨256, true, (4989/31250)⟩, ⟨789, true, (179997/1000000)⟩, ⟨126, true, (24489/250000)⟩, ⟨46, true, (181929/1000000)⟩, ⟨369, true, (19879/125000)⟩, ⟨139, true, (76529/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 31, 37, 40, 42, 45, 46, 47, 48, 50, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 1, [8, 65, 63], ⟨234, true, (108999/250000)⟩⟩, ⟨.polynomial 50, [18, 65, 35], ⟨239, true, (15297/31250)⟩⟩, ⟨.polynomial 94, [17, 34, 23], ⟨124, true, (17151/31250)⟩⟩, ⟨.polynomial 51, [18, 67, 23], ⟨249, true, (73801/125000)⟩⟩, ⟨.polynomial 74, [34, 36, 23], ⟨125, true, (211873/500000)⟩⟩, ⟨.polynomial 52, [35, 69, 23], ⟨259, true, (424157/1000000)⟩⟩, ⟨.polynomial 54, [22, 70, 17], ⟨289, true, (510567/1000000)⟩⟩, ⟨.polynomial 55, [70, 14, 36], ⟨134, true, (615157/1000000)⟩⟩]
def state53 : List Endpoint := [⟨134, true, (615157/1000000)⟩, ⟨289, true, (510567/1000000)⟩, ⟨259, true, (424157/1000000)⟩, ⟨125, true, (211873/500000)⟩, ⟨249, true, (73801/125000)⟩, ⟨124, true, (17151/31250)⟩, ⟨239, true, (15297/31250)⟩, ⟨234, true, (108999/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 57, [71, 14, 22], ⟨349, true, (507107/1000000)⟩⟩, ⟨.polynomial 82, [63, 23, 40], ⟨489, true, (106223/250000)⟩⟩, ⟨.polynomial 3, [9, 71, 33, 35, 50], ⟨235, true, (415761/1000000)⟩⟩, ⟨.polynomial 58, [34, 70, 77, 18, 47], ⟨138, true, (77059/500000)⟩⟩, ⟨.polynomial 59, [78, 18, 10, 71, 48], ⟨389, true, (147491/1000000)⟩⟩, ⟨.polynomial 60, [78, 4, 9, 76, 59], ⟨479, true, (38663/250000)⟩⟩, ⟨.polynomial 83, [40, 69, 10, 70, 51], ⟨245, true, (291499/1000000)⟩⟩, ⟨.polynomial 89, [85, 73, 15, 40, 37], ⟨45, true, (33901/125000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (33901/125000)⟩, ⟨245, true, (291499/1000000)⟩, ⟨479, true, (38663/250000)⟩, ⟨389, true, (147491/1000000)⟩, ⟨138, true, (77059/500000)⟩, ⟨235, true, (415761/1000000)⟩, ⟨489, true, (106223/250000)⟩, ⟨349, true, (507107/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [19, 76, 26, 8, 66], ⟨146, true, (101119/500000)⟩⟩, ⟨.polynomial 61, [17, 77, 27, 78, 67], ⟨156, true, (166929/1000000)⟩⟩, ⟨.polynomial 63, [10, 71, 53, 76, 40], ⟨149, true, (54979/500000)⟩⟩, ⟨.polynomial 84, [11, 70, 79, 0, 21], ⟨139, true, (155801/1000000)⟩⟩, ⟨.polynomial 64, [44, 71, 1, 48, 22], ⟨189, true, (135617/1000000)⟩⟩, ⟨.polynomial 76, [19, 76, 15, 12, 63], ⟨359, true, (14867/50000)⟩⟩, ⟨.polynomial 85, [16, 12, 15, 77, 64], ⟨589, true, (259789/1000000)⟩⟩, ⟨.polynomial 86, [83, 24, 74, 28, 3, 56, 72], ⟨369, true, (32459/200000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (32459/200000)⟩, ⟨589, true, (259789/1000000)⟩, ⟨359, true, (14867/50000)⟩, ⟨189, true, (135617/1000000)⟩, ⟨139, true, (155801/1000000)⟩, ⟨149, true, (54979/500000)⟩, ⟨156, true, (166929/1000000)⟩, ⟨146, true, (101119/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [23, 34, 16, 96, 47, 57, 67], ⟨36, true, (5601/25000)⟩⟩, ⟨.polynomial 66, [50, 35, 83, 0, 17, 93, 47], ⟨46, true, (184091/1000000)⟩⟩, ⟨.polynomial 87, [29, 90, 7, 98, 93, 41, 74], ⟨126, true, (6197/62500)⟩⟩, ⟨.polynomial 88, [79, 18, 4, 90, 39, 89, 68], ⟨789, true, (184671/1000000)⟩⟩, ⟨.polynomial 20, [102, 88, 96, 51, 100, 89, 78], ⟨256, true, (80107/500000)⟩⟩, ⟨.polynomial 23, [0, 9, 93, 90, 23, 89, 73], ⟨569, true, (86113/500000)⟩⟩, ⟨.polynomial 92, [106, 59, 34, 95, 103, 93, 74], ⟨47, true, (12591/125000)⟩⟩, ⟨.polynomial 77, [92, 96, 26, 94, 54, 88, 76], ⟨147, true, (171313/1000000)⟩⟩]
def state56 : List Endpoint := [⟨147, true, (171313/1000000)⟩, ⟨47, true, (12591/125000)⟩, ⟨569, true, (86113/500000)⟩, ⟨256, true, (80107/500000)⟩, ⟨789, true, (184671/1000000)⟩, ⟨126, true, (6197/62500)⟩, ⟨46, true, (184091/1000000)⟩, ⟨36, true, (5601/25000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 69, [24, 84, 20, 89, 94, 45, 70], ⟨357, true, (30639/250000)⟩⟩, ⟨.polynomial 78, [95, 6, 59, 93, 99, 16, 79], ⟨168, true, (25159/250000)⟩⟩, ⟨.polynomial 93, [109, 85, 37, 98, 107, 54, 77], ⟨69, true, (9993/100000)⟩⟩, ⟨.polynomial 28, [40, 87, 19, 94, 105, 89, 76], ⟨78, true, (50727/200000)⟩⟩, ⟨.polynomial 70, [35, 63, 33, 95, 59, 90, 76], ⟨278, true, (228583/1000000)⟩⟩, ⟨.polynomial 30, [95, 96, 98, 91, 29, 89, 78], ⟨178, true, (31349/125000)⟩⟩, ⟨.polynomial 31, [47, 7, 101], ⟨34, true, (30189/62500)⟩⟩, ⟨.polynomial 32, [13, 49, 22], ⟨14, true, (524559/1000000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (524559/1000000)⟩, ⟨34, true, (30189/62500)⟩, ⟨178, true, (31349/125000)⟩, ⟨278, true, (228583/1000000)⟩, ⟨78, true, (50727/200000)⟩, ⟨69, true, (9993/100000)⟩, ⟨168, true, (25159/250000)⟩, ⟨357, true, (30639/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨14, true, (524559/1000000)⟩, ⟨34, true, (30189/62500)⟩, ⟨178, true, (31349/125000)⟩, ⟨278, true, (228583/1000000)⟩, ⟨78, true, (50727/200000)⟩, ⟨69, true, (9993/100000)⟩, ⟨168, true, (25159/250000)⟩, ⟨357, true, (30639/250000)⟩, ⟨147, true, (171313/1000000)⟩, ⟨47, true, (12591/125000)⟩, ⟨569, true, (86113/500000)⟩, ⟨256, true, (80107/500000)⟩, ⟨789, true, (184671/1000000)⟩, ⟨126, true, (6197/62500)⟩, ⟨46, true, (184091/1000000)⟩, ⟨36, true, (5601/25000)⟩, ⟨369, true, (32459/200000)⟩, ⟨359, true, (14867/50000)⟩, ⟨189, true, (135617/1000000)⟩, ⟨139, true, (155801/1000000)⟩, ⟨149, true, (54979/500000)⟩, ⟨156, true, (166929/1000000)⟩, ⟨146, true, (101119/500000)⟩, ⟨245, true, (291499/1000000)⟩, ⟨479, true, (38663/250000)⟩, ⟨389, true, (147491/1000000)⟩, ⟨138, true, (77059/500000)⟩, ⟨235, true, (415761/1000000)⟩, ⟨289, true, (510567/1000000)⟩, ⟨249, true, (73801/125000)⟩, ⟨234, true, (108999/250000)⟩, ⟨379, true, (65553/250000)⟩, ⟨137, true, (351843/1000000)⟩, ⟨237, true, (62499/250000)⟩, ⟨16, true, (13823/100000)⟩, ⟨246, true, (250151/1000000)⟩, ⟨268, true, (231299/1000000)⟩, ⟨469, true, (247257/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 33, 36, 39, 46, 47, 48, 50, 55, 56, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 80, [14, 5, 37], ⟨49, true, (265639/500000)⟩⟩, ⟨.polynomial 96, [10, 5, 57], ⟨48, true, (447363/1000000)⟩⟩, ⟨.polynomial 71, [72, 36, 23], ⟨15, true, (398159/1000000)⟩⟩, ⟨.polynomial 33, [73, 8, 13], ⟨59, true, (91289/250000)⟩⟩, ⟨.polynomial 97, [39, 17, 26], ⟨124, true, (551541/1000000)⟩⟩, ⟨.polynomial 36, [72, 8, 61], ⟨248, true, (414583/1000000)⟩⟩, ⟨.polynomial 37, [17, 19, 27], ⟨125, true, (85259/200000)⟩⟩, ⟨.polynomial 38, [18, 73, 17], ⟨259, true, (2659/6250)⟩⟩]
def state58 : List Endpoint := [⟨259, true, (2659/6250)⟩, ⟨125, true, (85259/200000)⟩, ⟨248, true, (414583/1000000)⟩, ⟨124, true, (551541/1000000)⟩, ⟨59, true, (91289/250000)⟩, ⟨15, true, (398159/1000000)⟩, ⟨48, true, (447363/1000000)⟩, ⟨49, true, (265639/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [21, 44, 14], ⟨128, true, (431087/1000000)⟩⟩, ⟨.polynomial 41, [74, 16, 68], ⟨345, true, (77139/250000)⟩⟩, ⟨.polynomial 72, [75, 42, 18], ⟨134, true, (154039/250000)⟩⟩, ⟨.polynomial 42, [76, 42, 35], ⟨349, true, (63733/125000)⟩⟩, ⟨.polynomial 43, [20, 68, 14], ⟨148, true, (103021/200000)⟩⟩, ⟨.polynomial 44, [43], ⟨123, true, (108999/250000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (172861/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [67, 77, 49, 30, 15, 4], ⟨146, true, (40593/200000)⟩⟩]
def state59 : List Endpoint := [⟨146, true, (40593/200000)⟩, ⟨135, false, (172861/250000)⟩, ⟨123, true, (108999/250000)⟩, ⟨148, true, (103021/200000)⟩, ⟨349, true, (63733/125000)⟩, ⟨134, true, (154039/250000)⟩, ⟨345, true, (77139/250000)⟩, ⟨128, true, (431087/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 78, 50, 31, 15, 4, 36], ⟨469, true, (63271/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [69, 79, 51, 32, 14, 80], ⟨156, true, (522/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [70, 80, 52, 33, 14, 35, 73], ⟨569, true, (174147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [70, 3, 53, 33, 97, 49, 5], ⟨236, true, (239821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [71, 4, 54, 34, 93, 14, 11], ⟨268, true, (23469/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [70, 3, 55, 91, 98, 44, 16], ⟨246, true, (125797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [70, 87, 89, 55, 51, 10], ⟨479, true, (969/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [71, 88, 90, 56, 16, 86, 83], ⟨157, true, (44681/200000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (44681/200000)⟩, ⟨479, true, (969/6250)⟩, ⟨246, true, (125797/500000)⟩, ⟨268, true, (23469/100000)⟩, ⟨236, true, (239821/1000000)⟩, ⟨569, true, (174147/1000000)⟩, ⟨156, true, (522/3125)⟩, ⟨469, true, (63271/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [72, 89, 91, 57, 16, 41, 81], ⟨579, true, (84319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 87, 38, 5, 53, 50, 43], ⟨689, true, (38047/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 9, 92, 4, 101, 26, 95], ⟨16, true, (13879/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [68, 81, 83, 86, 28, 99, 98], ⟨37, true, (57931/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [69, 82, 84, 87, 58, 55, 96], ⟨237, true, (251371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [70, 83, 85, 88, 18, 92, 55], ⟨137, true, (70673/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [71, 84, 86, 89, 18, 47, 55], ⟨379, true, (269339/1000000)⟩⟩, ⟨.polynomial 47, [3, 40, 96], ⟨34, true, (483383/1000000)⟩⟩]
def state61 : List Endpoint := [⟨34, true, (483383/1000000)⟩, ⟨379, true, (269339/1000000)⟩, ⟨137, true, (70673/200000)⟩, ⟨237, true, (251371/1000000)⟩, ⟨37, true, (57931/200000)⟩, ⟨16, true, (13879/100000)⟩, ⟨689, true, (38047/200000)⟩, ⟨579, true, (84319/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨34, true, (483383/1000000)⟩, ⟨379, true, (269339/1000000)⟩, ⟨137, true, (70673/200000)⟩, ⟨237, true, (251371/1000000)⟩, ⟨37, true, (57931/200000)⟩, ⟨16, true, (13879/100000)⟩, ⟨689, true, (38047/200000)⟩, ⟨579, true, (84319/500000)⟩, ⟨157, true, (44681/200000)⟩, ⟨479, true, (969/6250)⟩, ⟨246, true, (125797/500000)⟩, ⟨268, true, (23469/100000)⟩, ⟨236, true, (239821/1000000)⟩, ⟨569, true, (174147/1000000)⟩, ⟨156, true, (522/3125)⟩, ⟨469, true, (63271/250000)⟩, ⟨146, true, (40593/200000)⟩, ⟨135, false, (172861/250000)⟩, ⟨123, true, (108999/250000)⟩, ⟨148, true, (103021/200000)⟩, ⟨345, true, (77139/250000)⟩, ⟨248, true, (414583/1000000)⟩, ⟨48, true, (447363/1000000)⟩, ⟨178, true, (31349/125000)⟩, ⟨69, true, (9993/100000)⟩, ⟨168, true, (25159/250000)⟩, ⟨147, true, (171313/1000000)⟩, ⟨256, true, (80107/500000)⟩, ⟨789, true, (184671/1000000)⟩, ⟨126, true, (6197/62500)⟩, ⟨46, true, (184091/1000000)⟩, ⟨36, true, (5601/25000)⟩, ⟨369, true, (32459/200000)⟩, ⟨139, true, (155801/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 26, 30, 34, 37, 38, 40, 43, 44, 45, 46, 47, 48, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 48, [31, 5, 58], ⟨13, true, (45583/100000)⟩⟩, ⟨.polynomial 73, [31, 6, 17], ⟨14, true, (262923/500000)⟩⟩, ⟨.polynomial 73, [49, 32, 7], ⟨146, false, (107527/250000)⟩⟩, ⟨.polynomial 81, [33, 27, 18], ⟨49, true, (107421/200000)⟩⟩, ⟨.polynomial 0, [70, 9, 18], ⟨15, true, (39883/100000)⟩⟩, ⟨.polynomial 1, [8, 68, 66], ⟨234, true, (437371/1000000)⟩⟩, ⟨.polynomial 50, [18, 68, 38], ⟨239, true, (123779/250000)⟩⟩, ⟨.polynomial 94, [17, 36, 23], ⟨124, true, (553711/1000000)⟩⟩]
def state62 : List Endpoint := [⟨124, true, (553711/1000000)⟩, ⟨239, true, (123779/250000)⟩, ⟨234, true, (437371/1000000)⟩, ⟨15, true, (39883/100000)⟩, ⟨49, true, (107421/200000)⟩, ⟨146, false, (107527/250000)⟩, ⟨14, true, (262923/500000)⟩, ⟨13, true, (45583/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [18, 70, 23], ⟨249, true, (298839/500000)⟩⟩, ⟨.polynomial 74, [36, 38, 23], ⟨125, true, (213203/500000)⟩⟩, ⟨.polynomial 52, [37, 72, 23], ⟨259, true, (427361/1000000)⟩⟩, ⟨.polynomial 54, [22, 73, 17], ⟨289, true, (20717/40000)⟩⟩, ⟨.polynomial 55, [73, 14, 38], ⟨134, true, (308839/500000)⟩⟩, ⟨.polynomial 57, [74, 14, 22], ⟨349, true, (517379/1000000)⟩⟩, ⟨.polynomial 82, [66, 23, 42], ⟨489, true, (432711/1000000)⟩⟩, ⟨.polynomial 3, [9, 74, 33, 35, 53], ⟨235, true, (417791/1000000)⟩⟩]
def state63 : List Endpoint := [⟨235, true, (417791/1000000)⟩, ⟨489, true, (432711/1000000)⟩, ⟨349, true, (517379/1000000)⟩, ⟨134, true, (308839/500000)⟩, ⟨289, true, (20717/40000)⟩, ⟨259, true, (427361/1000000)⟩, ⟨125, true, (213203/500000)⟩, ⟨249, true, (298839/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [34, 73, 80, 18, 50], ⟨138, true, (154877/1000000)⟩⟩, ⟨.polynomial 59, [81, 18, 10, 74, 51], ⟨389, true, (149991/1000000)⟩⟩, ⟨.polynomial 98, [40, 71, 14, 72, 53], ⟨45, true, (27477/100000)⟩⟩, ⟨.polynomial 60, [82, 5, 10, 80, 63], ⟨479, true, (39281/250000)⟩⟩, ⟨.polynomial 83, [41, 73, 11, 74, 55], ⟨245, true, (294649/1000000)⟩⟩, ⟨.polynomial 95, [19, 79, 26, 8, 69], ⟨146, true, (203989/1000000)⟩⟩, ⟨.polynomial 61, [17, 80, 27, 81, 70], ⟨156, true, (5237/31250)⟩⟩, ⟨.polynomial 63, [10, 74, 56, 79, 40], ⟨149, true, (110907/1000000)⟩⟩]
def state64 : List Endpoint := [⟨149, true, (110907/1000000)⟩, ⟨156, true, (5237/31250)⟩, ⟨146, true, (203989/1000000)⟩, ⟨245, true, (294649/1000000)⟩, ⟨479, true, (39281/250000)⟩, ⟨45, true, (27477/100000)⟩, ⟨389, true, (149991/1000000)⟩, ⟨138, true, (154877/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [11, 73, 82, 0, 21], ⟨139, true, (78769/500000)⟩⟩, ⟨.polynomial 64, [44, 74, 1, 50, 22], ⟨189, true, (8583/62500)⟩⟩, ⟨.polynomial 76, [19, 79, 15, 12, 66], ⟨359, true, (304797/1000000)⟩⟩, ⟨.polynomial 85, [16, 12, 15, 80, 67], ⟨589, true, (53187/200000)⟩⟩, ⟨.polynomial 86, [86, 24, 77, 28, 3, 58, 75], ⟨369, true, (164553/1000000)⟩⟩, ⟨.polynomial 65, [23, 34, 16, 99, 47, 59, 70], ⟨36, true, (226367/1000000)⟩⟩, ⟨.polynomial 66, [50, 35, 86, 0, 17, 96, 47], ⟨46, true, (185447/1000000)⟩⟩, ⟨.polynomial 87, [29, 93, 7, 101, 96, 41, 77], ⟨126, true, (99979/1000000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (99979/1000000)⟩, ⟨46, true, (185447/1000000)⟩, ⟨36, true, (226367/1000000)⟩, ⟨369, true, (164553/1000000)⟩, ⟨589, true, (53187/200000)⟩, ⟨359, true, (304797/1000000)⟩, ⟨189, true, (8583/62500)⟩, ⟨139, true, (78769/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [82, 18, 4, 93, 39, 92, 71], ⟨789, true, (188233/1000000)⟩⟩, ⟨.polynomial 20, [105, 91, 99, 51, 103, 92, 81], ⟨256, true, (32109/200000)⟩⟩, ⟨.polynomial 92, [108, 60, 33, 97, 105, 95, 76], ⟨47, true, (25369/250000)⟩⟩, ⟨.polynomial 77, [94, 98, 25, 96, 53, 90, 78], ⟨147, true, (42983/250000)⟩⟩, ⟨.polynomial 69, [23, 86, 19, 91, 96, 44, 72], ⟨357, true, (1922/15625)⟩⟩, ⟨.polynomial 78, [97, 5, 58, 95, 101, 15, 81], ⟨168, true, (101251/1000000)⟩⟩, ⟨.polynomial 93, [111, 87, 36, 100, 109, 53, 79], ⟨69, true, (4043/40000)⟩⟩, ⟨.polynomial 28, [39, 89, 20, 96, 107, 91, 78], ⟨78, true, (127323/500000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (127323/500000)⟩, ⟨69, true, (4043/40000)⟩, ⟨168, true, (101251/1000000)⟩, ⟨357, true, (1922/15625)⟩, ⟨147, true, (42983/250000)⟩, ⟨47, true, (25369/250000)⟩, ⟨256, true, (32109/200000)⟩, ⟨789, true, (188233/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨78, true, (127323/500000)⟩, ⟨69, true, (4043/40000)⟩, ⟨168, true, (101251/1000000)⟩, ⟨357, true, (1922/15625)⟩, ⟨147, true, (42983/250000)⟩, ⟨47, true, (25369/250000)⟩, ⟨256, true, (32109/200000)⟩, ⟨789, true, (188233/1000000)⟩, ⟨126, true, (99979/1000000)⟩, ⟨46, true, (185447/1000000)⟩, ⟨36, true, (226367/1000000)⟩, ⟨369, true, (164553/1000000)⟩, ⟨359, true, (304797/1000000)⟩, ⟨189, true, (8583/62500)⟩, ⟨139, true, (78769/500000)⟩, ⟨149, true, (110907/1000000)⟩, ⟨156, true, (5237/31250)⟩, ⟨146, true, (203989/1000000)⟩, ⟨245, true, (294649/1000000)⟩, ⟨479, true, (39281/250000)⟩, ⟨389, true, (149991/1000000)⟩, ⟨138, true, (154877/1000000)⟩, ⟨235, true, (417791/1000000)⟩, ⟨134, true, (308839/500000)⟩, ⟨289, true, (20717/40000)⟩, ⟨249, true, (298839/500000)⟩, ⟨124, true, (553711/1000000)⟩, ⟨234, true, (437371/1000000)⟩, ⟨379, true, (269339/1000000)⟩, ⟨137, true, (70673/200000)⟩, ⟨237, true, (251371/1000000)⟩, ⟨37, true, (57931/200000)⟩, ⟨16, true, (13879/100000)⟩, ⟨246, true, (125797/500000)⟩, ⟨268, true, (23469/100000)⟩, ⟨569, true, (174147/1000000)⟩, ⟨469, true, (63271/250000)⟩, ⟨123, true, (108999/250000)⟩, ⟨178, true, (31349/125000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 31, 32, 34, 41, 42, 43, 44, 45, 50, 51, 53, 55, 58, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 70, [27, 38, 26, 62, 37, 57, 43], ⟨278, true, (230157/1000000)⟩⟩, ⟨.polynomial 30, [62, 63, 65, 58, 24, 56, 45], ⟨178, true, (251291/1000000)⟩⟩, ⟨.polynomial 31, [33, 7, 68], ⟨34, true, (484131/1000000)⟩⟩, ⟨.polynomial 32, [12, 35, 20], ⟨14, true, (264113/500000)⟩⟩, ⟨.polynomial 80, [13, 5, 40], ⟨49, true, (269803/500000)⟩⟩, ⟨.polynomial 96, [10, 5, 62], ⟨48, true, (224561/500000)⟩⟩, ⟨.polynomial 71, [77, 38, 22], ⟨15, true, (199687/500000)⟩⟩, ⟨.polynomial 33, [78, 8, 42], ⟨59, true, (184111/500000)⟩⟩]
def state67 : List Endpoint := [⟨59, true, (184111/500000)⟩, ⟨15, true, (199687/500000)⟩, ⟨48, true, (224561/500000)⟩, ⟨49, true, (269803/500000)⟩, ⟨14, true, (264113/500000)⟩, ⟨34, true, (484131/1000000)⟩, ⟨178, true, (251291/1000000)⟩, ⟨278, true, (230157/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 97, [41, 16, 25], ⟨124, true, (277781/500000)⟩⟩, ⟨.polynomial 36, [77, 8, 66], ⟨248, true, (416157/1000000)⟩⟩, ⟨.polynomial 37, [16, 18, 26], ⟨125, true, (107027/250000)⟩⟩, ⟨.polynomial 38, [17, 78, 46], ⟨259, true, (106923/250000)⟩⟩, ⟨.polynomial 39, [20, 46, 14], ⟨128, true, (5449/12500)⟩⟩, ⟨.polynomial 41, [79, 16, 73], ⟨345, true, (19313/62500)⟩⟩, ⟨.polynomial 72, [80, 43, 18], ⟨134, true, (618297/1000000)⟩⟩, ⟨.polynomial 42, [81, 43, 34], ⟨349, true, (519463/1000000)⟩⟩]
def state68 : List Endpoint := [⟨349, true, (519463/1000000)⟩, ⟨134, true, (618297/1000000)⟩, ⟨345, true, (19313/62500)⟩, ⟨128, true, (5449/12500)⟩, ⟨259, true, (106923/250000)⟩, ⟨125, true, (107027/250000)⟩, ⟨248, true, (416157/1000000)⟩, ⟨124, true, (277781/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 43, [20, 73, 14], ⟨148, true, (516223/1000000)⟩⟩, ⟨.polynomial 44, [44], ⟨123, true, (437371/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨135, false, (43187/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [72, 82, 51, 29, 15, 4], ⟨146, true, (40891/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [73, 83, 52, 30, 15, 4, 35], ⟨469, true, (257231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [74, 84, 53, 31, 14, 85], ⟨156, true, (167661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 85, 54, 32, 14, 34, 78], ⟨569, true, (551/3125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [75, 3, 55, 32, 102, 50, 5], ⟨236, true, (120643/500000)⟩⟩]
def state69 : List Endpoint := [⟨236, true, (120643/500000)⟩, ⟨569, true, (551/3125)⟩, ⟨156, true, (167661/1000000)⟩, ⟨469, true, (257231/1000000)⟩, ⟨146, true, (40891/200000)⟩, ⟨135, false, (43187/62500)⟩, ⟨123, true, (437371/1000000)⟩, ⟨148, true, (516223/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [76, 4, 56, 33, 98, 14, 11], ⟨268, true, (118509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 3, 57, 96, 103, 43, 16], ⟨246, true, (252923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [75, 92, 94, 56, 51, 10], ⟨479, true, (157417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [76, 93, 95, 57, 16, 91, 88], ⟨157, true, (223661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [77, 94, 96, 58, 16, 40, 86], ⟨579, true, (85003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 92, 37, 5, 53, 49, 42], ⟨689, true, (48219/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 9, 97, 4, 106, 26, 100], ⟨16, true, (139179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [73, 86, 88, 91, 28, 104, 103], ⟨37, true, (144959/500000)⟩⟩]
def state70 : List Endpoint := [⟨37, true, (144959/500000)⟩, ⟨16, true, (139179/1000000)⟩, ⟨689, true, (48219/250000)⟩, ⟨579, true, (85003/500000)⟩, ⟨157, true, (223661/1000000)⟩, ⟨479, true, (157417/1000000)⟩, ⟨246, true, (252923/1000000)⟩, ⟨268, true, (118509/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨37, true, (144959/500000)⟩, ⟨16, true, (139179/1000000)⟩, ⟨689, true, (48219/250000)⟩, ⟨579, true, (85003/500000)⟩, ⟨157, true, (223661/1000000)⟩, ⟨479, true, (157417/1000000)⟩, ⟨246, true, (252923/1000000)⟩, ⟨268, true, (118509/500000)⟩, ⟨236, true, (120643/500000)⟩, ⟨569, true, (551/3125)⟩, ⟨156, true, (167661/1000000)⟩, ⟨469, true, (257231/1000000)⟩, ⟨146, true, (40891/200000)⟩, ⟨135, false, (43187/62500)⟩, ⟨123, true, (437371/1000000)⟩, ⟨148, true, (516223/1000000)⟩, ⟨349, true, (519463/1000000)⟩, ⟨134, true, (618297/1000000)⟩, ⟨345, true, (19313/62500)⟩, ⟨248, true, (416157/1000000)⟩, ⟨48, true, (224561/500000)⟩, ⟨178, true, (251291/1000000)⟩, ⟨69, true, (4043/40000)⟩, ⟨168, true, (101251/1000000)⟩, ⟨147, true, (42983/250000)⟩, ⟨47, true, (25369/250000)⟩, ⟨256, true, (32109/200000)⟩, ⟨789, true, (188233/1000000)⟩, ⟨126, true, (99979/1000000)⟩, ⟨46, true, (185447/1000000)⟩, ⟨36, true, (226367/1000000)⟩, ⟨369, true, (164553/1000000)⟩, ⟨359, true, (304797/1000000)⟩, ⟨139, true, (78769/500000)⟩, ⟨389, true, (149991/1000000)⟩, ⟨138, true, (154877/1000000)⟩, ⟨235, true, (417791/1000000)⟩, ⟨234, true, (437371/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 30, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 52, 53, 54, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [41, 54, 56, 59, 37, 36, 68], ⟨237, true, (252181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [42, 55, 57, 60, 18, 64, 36], ⟨137, true, (11071/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [43, 56, 58, 61, 18, 34, 36], ⟨379, true, (274707/1000000)⟩⟩, ⟨.polynomial 47, [3, 28, 68], ⟨34, true, (242197/500000)⟩⟩, ⟨.polynomial 48, [34, 5, 66], ⟨13, true, (229273/500000)⟩⟩, ⟨.polynomial 73, [34, 6, 17], ⟨14, true, (529081/1000000)⟩⟩, ⟨.polynomial 73, [57, 35, 7], ⟨146, false, (428363/1000000)⟩⟩, ⟨.polynomial 81, [36, 29, 18], ⟨49, true, (543753/1000000)⟩⟩]
def state71 : List Endpoint := [⟨49, true, (543753/1000000)⟩, ⟨146, false, (428363/1000000)⟩, ⟨14, true, (529081/1000000)⟩, ⟨13, true, (229273/500000)⟩, ⟨34, true, (242197/500000)⟩, ⟨379, true, (274707/1000000)⟩, ⟨137, true, (11071/31250)⟩, ⟨237, true, (252181/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 0, [78, 9, 18], ⟨15, true, (2499/6250)⟩⟩, ⟨.polynomial 1, [8, 76, 74], ⟨234, true, (438181/1000000)⟩⟩, ⟨.polynomial 50, [18, 76, 41], ⟨239, true, (498839/1000000)⟩⟩, ⟨.polynomial 94, [17, 39, 23], ⟨124, true, (557357/1000000)⟩⟩, ⟨.polynomial 51, [18, 78, 23], ⟨249, true, (301577/500000)⟩⟩, ⟨.polynomial 74, [39, 41, 23], ⟨125, true, (85637/200000)⟩⟩, ⟨.polynomial 52, [40, 80, 23], ⟨259, true, (85973/200000)⟩⟩, ⟨.polynomial 54, [22, 81, 17], ⟨289, true, (261447/500000)⟩⟩]
def state72 : List Endpoint := [⟨289, true, (261447/500000)⟩, ⟨259, true, (85973/200000)⟩, ⟨125, true, (85637/200000)⟩, ⟨249, true, (301577/500000)⟩, ⟨124, true, (557357/1000000)⟩, ⟨239, true, (498839/1000000)⟩, ⟨234, true, (438181/1000000)⟩, ⟨15, true, (2499/6250)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [81, 14, 40], ⟨134, true, (154801/250000)⟩⟩, ⟨.polynomial 57, [82, 14, 22], ⟨349, true, (131281/250000)⟩⟩, ⟨.polynomial 82, [74, 23, 45], ⟨489, true, (8773/20000)⟩⟩, ⟨.polynomial 3, [9, 82, 33, 37, 61], ⟨235, true, (41899/100000)⟩⟩, ⟨.polynomial 58, [34, 81, 88, 18, 58], ⟨138, true, (6213/40000)⟩⟩, ⟨.polynomial 59, [89, 18, 10, 82, 59], ⟨389, true, (75887/500000)⟩⟩, ⟨.polynomial 98, [42, 79, 14, 80, 61], ⟨45, true, (277667/1000000)⟩⟩, ⟨.polynomial 60, [90, 5, 10, 88, 71], ⟨479, true, (158987/1000000)⟩⟩]
def state73 : List Endpoint := [⟨479, true, (158987/1000000)⟩, ⟨45, true, (277667/1000000)⟩, ⟨389, true, (75887/500000)⟩, ⟨138, true, (6213/40000)⟩, ⟨235, true, (41899/100000)⟩, ⟨489, true, (8773/20000)⟩, ⟨349, true, (131281/250000)⟩, ⟨134, true, (154801/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 83, [43, 81, 11, 82, 63], ⟨245, true, (74263/250000)⟩⟩, ⟨.polynomial 95, [19, 87, 26, 8, 77], ⟨146, true, (205131/1000000)⟩⟩, ⟨.polynomial 61, [17, 88, 27, 89, 78], ⟨156, true, (168039/1000000)⟩⟩, ⟨.polynomial 63, [10, 82, 60, 87, 40], ⟨149, true, (13937/125000)⟩⟩, ⟨.polynomial 84, [11, 81, 90, 0, 21], ⟨139, true, (158639/1000000)⟩⟩, ⟨.polynomial 64, [44, 82, 1, 52, 22], ⟨189, true, (34607/250000)⟩⟩, ⟨.polynomial 76, [19, 87, 15, 12, 74], ⟨359, true, (310469/1000000)⟩⟩, ⟨.polynomial 85, [16, 12, 15, 88, 75], ⟨589, true, (270611/1000000)⟩⟩]
def state74 : List Endpoint := [⟨589, true, (270611/1000000)⟩, ⟨359, true, (310469/1000000)⟩, ⟨189, true, (34607/250000)⟩, ⟨139, true, (158639/1000000)⟩, ⟨149, true, (13937/125000)⟩, ⟨156, true, (168039/1000000)⟩, ⟨146, true, (205131/1000000)⟩, ⟨245, true, (74263/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 86, [94, 24, 85, 28, 3, 61, 83], ⟨369, true, (83027/500000)⟩⟩, ⟨.polynomial 65, [23, 34, 16, 107, 47, 62, 78], ⟨36, true, (227817/1000000)⟩⟩, ⟨.polynomial 66, [52, 35, 94, 0, 17, 104, 47], ⟨46, true, (186297/1000000)⟩⟩, ⟨.polynomial 87, [29, 101, 7, 109, 104, 41, 85], ⟨126, true, (100559/1000000)⟩⟩, ⟨.polynomial 88, [90, 18, 4, 101, 39, 100, 79], ⟨789, true, (190959/1000000)⟩⟩, ⟨.polynomial 20, [113, 99, 107, 51, 111, 100, 89], ⟨256, true, (160739/1000000)⟩⟩, ⟨.polynomial 92, [116, 62, 33, 105, 113, 103, 84], ⟨47, true, (50973/500000)⟩⟩, ⟨.polynomial 77, [102, 106, 25, 104, 53, 98, 86], ⟨147, true, (172321/1000000)⟩⟩]
def state75 : List Endpoint := [⟨147, true, (172321/1000000)⟩, ⟨47, true, (50973/500000)⟩, ⟨256, true, (160739/1000000)⟩, ⟨789, true, (190959/1000000)⟩, ⟨126, true, (100559/1000000)⟩, ⟨46, true, (186297/1000000)⟩, ⟨36, true, (227817/1000000)⟩, ⟨369, true, (83027/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨147, true, (172321/1000000)⟩, ⟨47, true, (50973/500000)⟩, ⟨256, true, (160739/1000000)⟩, ⟨789, true, (190959/1000000)⟩, ⟨126, true, (100559/1000000)⟩, ⟨46, true, (186297/1000000)⟩, ⟨36, true, (227817/1000000)⟩, ⟨369, true, (83027/500000)⟩, ⟨359, true, (310469/1000000)⟩, ⟨189, true, (34607/250000)⟩, ⟨139, true, (158639/1000000)⟩, ⟨149, true, (13937/125000)⟩, ⟨156, true, (168039/1000000)⟩, ⟨146, true, (205131/1000000)⟩, ⟨245, true, (74263/250000)⟩, ⟨479, true, (158987/1000000)⟩, ⟨45, true, (277667/1000000)⟩, ⟨389, true, (75887/500000)⟩, ⟨138, true, (6213/40000)⟩, ⟨235, true, (41899/100000)⟩, ⟨134, true, (154801/250000)⟩, ⟨289, true, (261447/500000)⟩, ⟨249, true, (301577/500000)⟩, ⟨124, true, (557357/1000000)⟩, ⟨234, true, (438181/1000000)⟩, ⟨14, true, (529081/1000000)⟩, ⟨34, true, (242197/500000)⟩, ⟨379, true, (274707/1000000)⟩, ⟨137, true, (11071/31250)⟩, ⟨237, true, (252181/1000000)⟩, ⟨37, true, (144959/500000)⟩, ⟨16, true, (139179/1000000)⟩, ⟨157, true, (223661/1000000)⟩, ⟨246, true, (252923/1000000)⟩, ⟨268, true, (118509/500000)⟩, ⟨569, true, (551/3125)⟩, ⟨469, true, (257231/1000000)⟩, ⟨123, true, (437371/1000000)⟩, ⟨248, true, (416157/1000000)⟩, ⟨178, true, (251291/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 28, 30, 34, 36, 37, 38, 39, 40, 41, 44, 46, 47, 49, 51, 54, 59, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 69, [20, 55, 18, 60, 65, 32, 42], ⟨357, true, (30821/250000)⟩⟩, ⟨.polynomial 78, [66, 5, 39, 64, 70, 14, 50], ⟨168, true, (25429/250000)⟩⟩, ⟨.polynomial 93, [80, 56, 27, 69, 78, 38, 49], ⟨69, true, (50929/500000)⟩⟩, ⟨.polynomial 28, [29, 58, 19, 65, 76, 60, 48], ⟨78, true, (255419/1000000)⟩⟩, ⟨.polynomial 70, [28, 43, 27, 66, 41, 61, 48], ⟨278, true, (231171/1000000)⟩⟩, ⟨.polynomial 30, [66, 67, 69, 62, 25, 60, 50], ⟨178, true, (31449/125000)⟩⟩, ⟨.polynomial 31, [36, 7, 72], ⟨34, true, (7576/15625)⟩⟩, ⟨.polynomial 32, [12, 38, 20], ⟨14, true, (530607/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (530607/1000000)⟩, ⟨34, true, (7576/15625)⟩, ⟨178, true, (31449/125000)⟩, ⟨278, true, (231171/1000000)⟩, ⟨78, true, (255419/1000000)⟩, ⟨69, true, (50929/500000)⟩, ⟨168, true, (25429/250000)⟩, ⟨357, true, (30821/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 80, [13, 5, 44], ⟨49, true, (272693/500000)⟩⟩, ⟨.polynomial 96, [10, 5, 66], ⟨48, true, (90073/200000)⟩⟩, ⟨.polynomial 71, [81, 41, 22], ⟨15, true, (200109/500000)⟩⟩, ⟨.polynomial 33, [82, 8, 46], ⟨59, true, (185589/500000)⟩⟩, ⟨.polynomial 97, [45, 16, 25], ⟨124, true, (558613/1000000)⟩⟩, ⟨.polynomial 36, [81, 8, 70], ⟨248, true, (417171/1000000)⟩⟩, ⟨.polynomial 37, [16, 18, 26], ⟨125, true, (429337/1000000)⟩⟩, ⟨.polynomial 38, [17, 82, 50], ⟨259, true, (430059/1000000)⟩⟩]
def state77 : List Endpoint := [⟨259, true, (430059/1000000)⟩, ⟨125, true, (429337/1000000)⟩, ⟨248, true, (417171/1000000)⟩, ⟨124, true, (558613/1000000)⟩, ⟨59, true, (185589/500000)⟩, ⟨15, true, (200109/500000)⟩, ⟨48, true, (90073/200000)⟩, ⟨49, true, (272693/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 39, [20, 50, 14], ⟨128, true, (439293/1000000)⟩⟩, ⟨.polynomial 41, [83, 16, 77], ⟨345, true, (77321/250000)⟩⟩, ⟨.polynomial 72, [84, 46, 18], ⟨134, true, (619593/1000000)⟩⟩, ⟨.polynomial 42, [85, 46, 34], ⟨349, true, (263347/500000)⟩⟩, ⟨.polynomial 44, [44], ⟨123, true, (438181/1000000)⟩⟩, ⟨.polynomial 45, [3], ⟨135, false, (172679/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [75, 85, 53, 28, 14, 3], ⟨146, true, (51357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [76, 86, 54, 29, 14, 3, 34], ⟨469, true, (260193/1000000)⟩⟩]
def state78 : List Endpoint := [⟨469, true, (260193/1000000)⟩, ⟨146, true, (51357/250000)⟩, ⟨135, false, (172679/250000)⟩, ⟨123, true, (438181/1000000)⟩, ⟨349, true, (263347/500000)⟩, ⟨134, true, (619593/1000000)⟩, ⟨345, true, (77321/250000)⟩, ⟨128, true, (439293/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [77, 87, 55, 30, 13, 88], ⟨156, true, (42023/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [78, 88, 56, 31, 13, 33, 81], ⟨569, true, (89029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [78, 3, 57, 31, 105, 50, 5], ⟨236, true, (242203/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [79, 4, 58, 32, 101, 13, 10], ⟨268, true, (119297/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [78, 3, 59, 99, 106, 42, 15], ⟨246, true, (253931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [78, 95, 97, 58, 51, 9], ⟨479, true, (19901/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [79, 96, 98, 59, 15, 94, 91], ⟨157, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [80, 97, 99, 60, 15, 39, 89], ⟨579, true, (171139/1000000)⟩⟩]
def state79 : List Endpoint := [⟨579, true, (171139/1000000)⟩, ⟨157, true, (111917/500000)⟩, ⟨479, true, (19901/125000)⟩, ⟨246, true, (253931/1000000)⟩, ⟨268, true, (119297/500000)⟩, ⟨236, true, (242203/1000000)⟩, ⟨569, true, (89029/500000)⟩, ⟨156, true, (42023/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨579, true, (171139/1000000)⟩, ⟨157, true, (111917/500000)⟩, ⟨479, true, (19901/125000)⟩, ⟨246, true, (253931/1000000)⟩, ⟨268, true, (119297/500000)⟩, ⟨236, true, (242203/1000000)⟩, ⟨569, true, (89029/500000)⟩, ⟨156, true, (42023/250000)⟩, ⟨469, true, (260193/1000000)⟩, ⟨146, true, (51357/250000)⟩, ⟨135, false, (172679/250000)⟩, ⟨123, true, (438181/1000000)⟩, ⟨349, true, (263347/500000)⟩, ⟨134, true, (619593/1000000)⟩, ⟨345, true, (77321/250000)⟩, ⟨248, true, (417171/1000000)⟩, ⟨48, true, (90073/200000)⟩, ⟨14, true, (530607/1000000)⟩, ⟨34, true, (7576/15625)⟩, ⟨178, true, (31449/125000)⟩, ⟨69, true, (50929/500000)⟩, ⟨147, true, (172321/1000000)⟩, ⟨47, true, (50973/500000)⟩, ⟨256, true, (160739/1000000)⟩, ⟨789, true, (190959/1000000)⟩, ⟨126, true, (100559/1000000)⟩, ⟨46, true, (186297/1000000)⟩, ⟨36, true, (227817/1000000)⟩, ⟨369, true, (83027/500000)⟩, ⟨359, true, (310469/1000000)⟩, ⟨189, true, (34607/250000)⟩, ⟨139, true, (158639/1000000)⟩, ⟨389, true, (75887/500000)⟩, ⟨138, true, (6213/40000)⟩, ⟨235, true, (41899/100000)⟩, ⟨289, true, (261447/500000)⟩, ⟨234, true, (438181/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 24, 25, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 49, 50, 51, 53, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [45, 60, 25, 5, 35, 32, 30], ⟨689, true, (194637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 9, 65, 4, 73, 18, 68], ⟨16, true, (17429/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [42, 54, 56, 59, 20, 72, 71], ⟨37, true, (290093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [43, 55, 57, 60, 39, 37, 69], ⟨237, true, (252659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [44, 56, 58, 61, 17, 65, 37], ⟨137, true, (70963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [45, 57, 59, 62, 17, 34, 37], ⟨379, true, (278711/1000000)⟩⟩, ⟨.polynomial 47, [3, 28, 69], ⟨34, true, (485039/1000000)⟩⟩, ⟨.polynomial 48, [34, 5, 67], ⟨13, true, (460249/1000000)⟩⟩]
def state80 : List Endpoint := [⟨13, true, (460249/1000000)⟩, ⟨34, true, (485039/1000000)⟩, ⟨379, true, (278711/1000000)⟩, ⟨137, true, (70963/200000)⟩, ⟨237, true, (252659/1000000)⟩, ⟨37, true, (290093/1000000)⟩, ⟨16, true, (17429/125000)⟩, ⟨689, true, (194637/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 73, [34, 6, 17], ⟨14, true, (531157/1000000)⟩⟩, ⟨.polynomial 73, [58, 35, 7], ⟨146, false, (21363/50000)⟩⟩, ⟨.polynomial 81, [36, 30, 18], ⟨49, true, (137087/250000)⟩⟩, ⟨.polynomial 0, [79, 9, 18], ⟨15, true, (100131/250000)⟩⟩, ⟨.polynomial 1, [8, 77, 75], ⟨234, true, (438659/1000000)⟩⟩, ⟨.polynomial 50, [18, 77, 41], ⟨239, true, (501257/1000000)⟩⟩, ⟨.polynomial 94, [17, 39, 23], ⟨124, true, (279959/500000)⟩⟩, ⟨.polynomial 51, [18, 79, 23], ⟨249, true, (151781/250000)⟩⟩]
def state81 : List Endpoint := [⟨249, true, (151781/250000)⟩, ⟨124, true, (279959/500000)⟩, ⟨239, true, (501257/1000000)⟩, ⟨234, true, (438659/1000000)⟩, ⟨15, true, (100131/250000)⟩, ⟨49, true, (137087/250000)⟩, ⟨146, false, (21363/50000)⟩, ⟨14, true, (531157/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 52, [39, 80, 22], ⟨259, true, (431797/1000000)⟩⟩, ⟨.polynomial 54, [21, 81, 16], ⟨289, true, (526231/1000000)⟩⟩, ⟨.polynomial 55, [81, 13, 39], ⟨134, true, (77517/125000)⟩⟩, ⟨.polynomial 57, [82, 13, 21], ⟨349, true, (530919/1000000)⟩⟩, ⟨.polynomial 82, [74, 22, 44], ⟨489, true, (443167/1000000)⟩⟩, ⟨.polynomial 3, [8, 82, 32, 35, 62], ⟨235, true, (419703/1000000)⟩⟩, ⟨.polynomial 58, [33, 81, 88, 17, 59], ⟨138, true, (155591/1000000)⟩⟩, ⟨.polynomial 98, [39, 78, 12, 79, 61], ⟨45, true, (279673/1000000)⟩⟩]
def state82 : List Endpoint := [⟨45, true, (279673/1000000)⟩, ⟨138, true, (155591/1000000)⟩, ⟨235, true, (419703/1000000)⟩, ⟨489, true, (443167/1000000)⟩, ⟨349, true, (530919/1000000)⟩, ⟨134, true, (77517/125000)⟩, ⟨289, true, (526231/1000000)⟩, ⟨259, true, (431797/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 60, [89, 4, 8, 87, 70], ⟨479, true, (160363/1000000)⟩⟩, ⟨.polynomial 83, [40, 80, 9, 81, 63], ⟨245, true, (298777/1000000)⟩⟩, ⟨.polynomial 95, [17, 86, 24, 7, 76], ⟨146, true, (102929/500000)⟩⟩, ⟨.polynomial 61, [15, 87, 25, 88, 77], ⟨156, true, (84169/500000)⟩⟩, ⟨.polynomial 63, [9, 81, 59, 86, 38], ⟨149, true, (55931/500000)⟩⟩, ⟨.polynomial 84, [10, 80, 89, 0, 19], ⟨139, true, (159331/1000000)⟩⟩, ⟨.polynomial 76, [16, 85, 13, 10, 73], ⟨359, true, (157369/500000)⟩⟩, ⟨.polynomial 85, [14, 10, 13, 86, 74], ⟨589, true, (274157/1000000)⟩⟩]
def state83 : List Endpoint := [⟨589, true, (274157/1000000)⟩, ⟨359, true, (157369/500000)⟩, ⟨139, true, (159331/1000000)⟩, ⟨149, true, (55931/500000)⟩, ⟨156, true, (84169/500000)⟩, ⟨146, true, (102929/500000)⟩, ⟨245, true, (298777/1000000)⟩, ⟨479, true, (160363/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨589, true, (274157/1000000)⟩, ⟨359, true, (157369/500000)⟩, ⟨139, true, (159331/1000000)⟩, ⟨149, true, (55931/500000)⟩, ⟨156, true, (84169/500000)⟩, ⟨146, true, (102929/500000)⟩, ⟨245, true, (298777/1000000)⟩, ⟨479, true, (160363/1000000)⟩, ⟨45, true, (279673/1000000)⟩, ⟨138, true, (155591/1000000)⟩, ⟨235, true, (419703/1000000)⟩, ⟨349, true, (530919/1000000)⟩, ⟨134, true, (77517/125000)⟩, ⟨124, true, (279959/500000)⟩, ⟨234, true, (438659/1000000)⟩, ⟨49, true, (137087/250000)⟩, ⟨14, true, (531157/1000000)⟩, ⟨13, true, (460249/1000000)⟩, ⟨34, true, (485039/1000000)⟩, ⟨379, true, (278711/1000000)⟩, ⟨16, true, (17429/125000)⟩, ⟨579, true, (171139/1000000)⟩, ⟨157, true, (111917/500000)⟩, ⟨246, true, (253931/1000000)⟩, ⟨236, true, (242203/1000000)⟩, ⟨569, true, (89029/500000)⟩, ⟨469, true, (260193/1000000)⟩, ⟨135, false, (172679/250000)⟩, ⟨123, true, (438181/1000000)⟩, ⟨345, true, (77321/250000)⟩, ⟨178, true, (31449/125000)⟩, ⟨147, true, (172321/1000000)⟩, ⟨46, true, (186297/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 21, 23, 24, 25, 26, 30, 32, 33, 35, 37, 38, 40, 42, 43, 46, 51, 53, 58, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 86, [52, 15, 44, 18, 2, 32, 42], ⟨369, true, (167051/1000000)⟩⟩, ⟨.polynomial 65, [15, 21, 13, 63, 29, 33, 39], ⟨36, true, (45743/200000)⟩⟩, ⟨.polynomial 66, [31, 22, 52, 0, 14, 62, 29], ⟨46, true, (186827/1000000)⟩⟩, ⟨.polynomial 87, [19, 59, 6, 65, 62, 26, 44], ⟨126, true, (100947/1000000)⟩⟩, ⟨.polynomial 88, [49, 15, 4, 59, 25, 58, 40], ⟨789, true, (19303/100000)⟩⟩, ⟨.polynomial 20, [69, 57, 65, 33, 67, 58, 48], ⟨256, true, (160853/1000000)⟩⟩, ⟨.polynomial 92, [72, 37, 23, 63, 69, 61, 45], ⟨47, true, (102241/1000000)⟩⟩, ⟨.polynomial 69, [19, 52, 16, 56, 61, 29, 40], ⟨357, true, (123453/1000000)⟩⟩]
def state84 : List Endpoint := [⟨357, true, (123453/1000000)⟩, ⟨47, true, (102241/1000000)⟩, ⟨256, true, (160853/1000000)⟩, ⟨789, true, (19303/100000)⟩, ⟨126, true, (100947/1000000)⟩, ⟨46, true, (186827/1000000)⟩, ⟨36, true, (45743/200000)⟩, ⟨369, true, (167051/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 93, [73, 52, 24, 64, 71, 34, 46], ⟨69, true, (12799/125000)⟩⟩, ⟨.polynomial 28, [27, 54, 17, 60, 70, 56, 45], ⟨78, true, (255943/1000000)⟩⟩, ⟨.polynomial 70, [24, 40, 23, 61, 38, 57, 45], ⟨278, true, (231817/1000000)⟩⟩, ⟨.polynomial 99, [9, 31, 63], ⟨13, true, (461147/1000000)⟩⟩, ⟨.polynomial 32, [9, 32, 17], ⟨14, true, (532117/1000000)⟩⟩, ⟨.polynomial 80, [10, 4, 39], ⟨49, true, (137353/250000)⟩⟩, ⟨.polynomial 96, [7, 4, 61], ⟨48, true, (28199/62500)⟩⟩, ⟨.polynomial 71, [75, 35, 19], ⟨15, true, (40077/100000)⟩⟩]
def state85 : List Endpoint := [⟨15, true, (40077/100000)⟩, ⟨48, true, (28199/62500)⟩, ⟨49, true, (137353/250000)⟩, ⟨14, true, (532117/1000000)⟩, ⟨13, true, (461147/1000000)⟩, ⟨278, true, (231817/1000000)⟩, ⟨78, true, (255943/1000000)⟩, ⟨69, true, (12799/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨15, true, (40077/100000)⟩, ⟨48, true, (28199/62500)⟩, ⟨49, true, (137353/250000)⟩, ⟨14, true, (532117/1000000)⟩, ⟨13, true, (461147/1000000)⟩, ⟨278, true, (231817/1000000)⟩, ⟨78, true, (255943/1000000)⟩, ⟨69, true, (12799/125000)⟩, ⟨357, true, (123453/1000000)⟩, ⟨256, true, (160853/1000000)⟩, ⟨789, true, (19303/100000)⟩, ⟨126, true, (100947/1000000)⟩, ⟨36, true, (45743/200000)⟩, ⟨369, true, (167051/1000000)⟩, ⟨359, true, (157369/500000)⟩, ⟨149, true, (55931/500000)⟩, ⟨146, true, (102929/500000)⟩, ⟨245, true, (298777/1000000)⟩, ⟨479, true, (160363/1000000)⟩, ⟨235, true, (419703/1000000)⟩, ⟨234, true, (438659/1000000)⟩, ⟨379, true, (278711/1000000)⟩, ⟨16, true, (17429/125000)⟩, ⟨246, true, (253931/1000000)⟩, ⟨236, true, (242203/1000000)⟩, ⟨569, true, (89029/500000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 19, 21, 22, 23, 26, 30, 35, 36, 39, 40, 41, 50, 52, 53, 56, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 81] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 33, [44, 7, 25], ⟨59, true, (7469/20000)⟩⟩, ⟨.polynomial 100, [25, 41, 14], ⟨239, true, (251127/500000)⟩⟩, ⟨.polynomial 97, [25, 13, 18], ⟨124, true, (17523/31250)⟩⟩, ⟨.polynomial 36, [44, 8, 36], ⟨248, true, (417817/1000000)⟩⟩, ⟨.polynomial 38, [13, 44, 29], ⟨259, true, (431911/1000000)⟩⟩, ⟨.polynomial 41, [44, 13, 40], ⟨345, true, (309453/1000000)⟩⟩, ⟨.polynomial 42, [45, 27, 24], ⟨349, true, (266037/500000)⟩⟩, ⟨.polynomial 101, [40, 25, 17], ⟨489, true, (446393/1000000)⟩⟩]
def state86 : List Endpoint := [⟨489, true, (446393/1000000)⟩, ⟨349, true, (266037/500000)⟩, ⟨345, true, (309453/1000000)⟩, ⟨259, true, (431911/1000000)⟩, ⟨248, true, (417817/1000000)⟩, ⟨124, true, (17523/31250)⟩, ⟨239, true, (251127/500000)⟩, ⟨59, true, (7469/20000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 45, [2], ⟨135, false, (690547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [39, 45, 31, 21, 11, 2, 24], ⟨469, true, (262293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [40, 46, 32, 22, 10, 47], ⟨156, true, (168373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [41, 47, 33, 23, 10, 25, 43], ⟨569, true, (179363/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [41, 1, 34, 56, 58, 29, 9], ⟨246, true, (127321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 3, 53, 0, 58, 16, 56], ⟨16, true, (17449/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [41, 49, 22, 53, 18, 17, 14], ⟨17, true, (27949/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [41, 46, 48, 50, 35, 34, 57], ⟨237, true, (126471/500000)⟩⟩]
def state87 : List Endpoint := [⟨237, true, (126471/500000)⟩, ⟨17, true, (27949/62500)⟩, ⟨16, true, (17449/125000)⟩, ⟨246, true, (127321/500000)⟩, ⟨569, true, (179363/1000000)⟩, ⟨156, true, (168373/1000000)⟩, ⟨469, true, (262293/1000000)⟩, ⟨135, false, (690547/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-461147/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-28199/62500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-532117/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-7469/20000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-438659/1000000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-251127/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-417817/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-431911/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((690547/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((690547/1000000),[])]
def factor11 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((721/1000),[]), (1,[3, 10])]
def factor12 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-446393/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-55931/500000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-179363/1000000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-17449/125000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-126471/500000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-27949/62500),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-255943/1000000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-12799/125000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-100947/1000000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (461147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((461147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (28199/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((28199/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (532117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((532117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (7469/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((7469/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (438659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((438659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (251127/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((251127/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (417817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((417817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (431911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((431911/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (309453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((309453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (690547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((690547/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (446393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((446393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (55931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((55931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (179363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((179363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (17449/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((17449/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (126471/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((126471/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (27949/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((27949/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (255943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((255943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (12799/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((12799/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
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
  · have he := hb (⟨126, true, (100947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((100947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(138249/1000000)), ((31/251),(11291/40000)), ((625759/1000000),(220/251)), ((600197/1000000),(220/251)), ((324041/500000),(664807/1000000)), ((327811/500000),(25881/31250)), ((198091/1000000),(102971/500000)), ((524563/1000000),(534913/1000000)), ((317293/500000),(437081/500000)), ((47431/125000),(80569/125000)), ((784597/1000000),1), ((31/251),(308781/1000000)), ((31/251),(194773/1000000)), ((861213/1000000),1)]

def box0 : Box := [((31/251),(172189/500000)), ((31/251),(470329/1000000)), ((306211/500000),(220/251)), ((574689/1000000),(220/251)), ((274789/500000),(220/251)), ((327811/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(425311/1000000)), ((31/251),(100853/200000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(10949/31250)⟩, ⟨0,2,true,(306211/500000)⟩, ⟨0,5,true,(20301/31250)⟩, ⟨1,3,true,(574689/1000000)⟩, ⟨1,11,false,(425311/1000000)⟩, ⟨2,0,false,(172189/500000)⟩, ⟨2,5,true,(327811/500000)⟩, ⟨3,4,true,(274789/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(172189/500000)), ((31/251),(374241/1000000)), ((625759/1000000),(220/251)), ((600197/1000000),(220/251)), ((274789/500000),(220/251)), ((327811/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((723703/1000000),1), ((31/251),(425311/1000000)), ((31/251),(225211/500000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨3,12,false,(225211/500000)⟩, ⟨4,1,false,(47003/125000)⟩, ⟨4,2,true,(77997/125000)⟩, ⟨4,3,true,(582557/1000000)⟩, ⟨5,1,false,(374241/1000000)⟩, ⟨5,2,true,(625759/1000000)⟩, ⟨6,3,true,(600197/1000000)⟩, ⟨6,10,true,(723703/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(172189/500000)), ((31/251),(374241/1000000)), ((625759/1000000),(220/251)), ((600197/1000000),(220/251)), ((69427/125000),(664807/1000000)), ((327811/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((784597/1000000),1), ((31/251),(308781/1000000)), ((31/251),(55573/125000)), ((732679/1000000),1)]
def cutGroup2 : List Cut := [⟨6,11,false,(399803/1000000)⟩, ⟨7,4,true,(69427/125000)⟩, ⟨7,12,false,(55573/125000)⟩, ⟨8,10,true,(784597/1000000)⟩, ⟨9,4,false,(91713/125000)⟩, ⟨10,4,false,(724579/1000000)⟩, ⟨11,4,false,(664807/1000000)⟩, ⟨11,11,false,(308781/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(172189/500000)), ((31/251),(374241/1000000)), ((625759/1000000),(220/251)), ((600197/1000000),(220/251)), ((69427/125000),(664807/1000000)), ((327811/500000),(25881/31250)), ((198091/1000000),(390491/1000000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((784597/1000000),1), ((31/251),(308781/1000000)), ((31/251),(77507/200000)), ((859489/1000000),1)]
def cutGroup3 : List Cut := [⟨12,12,false,(221251/500000)⟩, ⟨13,13,true,(371479/500000)⟩, ⟨14,5,false,(25881/31250)⟩, ⟨14,12,false,(78951/200000)⟩, ⟨14,13,true,(859489/1000000)⟩, ⟨15,12,false,(77507/200000)⟩, ⟨16,6,true,(198091/1000000)⟩, ⟨17,6,false,(390491/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(138249/1000000)), ((31/251),(374241/1000000)), ((625759/1000000),(220/251)), ((600197/1000000),(220/251)), ((324041/500000),(664807/1000000)), ((327811/500000),(25881/31250)), ((198091/1000000),(390491/1000000)), ((88279/250000),(534913/1000000)), ((317293/500000),(437081/500000)), ((47431/125000),(161721/250000)), ((784597/1000000),1), ((31/251),(308781/1000000)), ((31/251),(77507/200000)), ((859489/1000000),1)]
def cutGroup4 : List Cut := [⟨17,7,false,(534913/1000000)⟩, ⟨18,9,true,(335917/1000000)⟩, ⟨19,0,false,(79499/250000)⟩, ⟨19,8,true,(317293/500000)⟩, ⟨20,8,false,(437081/500000)⟩, ⟨21,9,true,(47431/125000)⟩, ⟨22,0,false,(138249/1000000)⟩, ⟨22,4,true,(324041/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨22,6,false,(102971/500000)⟩, ⟨22,7,true,(524563/1000000)⟩, ⟨23,12,false,(194773/1000000)⟩, ⟨23,13,true,(861213/1000000)⟩, ⟨24,9,false,(80569/125000)⟩, ⟨25,1,false,(11291/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor26.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor26 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_false p hbox hs hstate87


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpmm
