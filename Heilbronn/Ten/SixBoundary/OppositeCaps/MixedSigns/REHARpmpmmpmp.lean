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

/-! The scalar contradiction of the HA/RE route Rpmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (485825527/1575025000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52649305253/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52649305253/63001000000))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (65686824075427/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-65686824075427/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 3 5 8
def clause : Clause := [[(1,[235, 689]), (-1,[358, 269]), (-1,[258, 369]), (-1,[238, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (1,[346, 278]), (-1,[246, 378]), (-1,[236, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 2 3 5 9
def clause : Clause := [[(1,[235, 479]), (-1,[359, 247]), (-1,[259, 347]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 67, 64], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [79, 39, 71, 59, 15], ⟨38, true, (99877/1000000)⟩⟩, ⟨.polynomial 2, [73, 41, 72, 44, 6], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 3, [63, 43, 62, 48, 6], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 4, [64, 43, 0, 46, 8], ⟨237, true, (53033/500000)⟩⟩, ⟨.polynomial 5, [50, 42, 48, 45, 8], ⟨356, true, (49551/250000)⟩⟩, ⟨.polynomial 6, [66, 41, 62, 51, 9], ⟨245, true, (106963/500000)⟩⟩, ⟨.polynomial 7, [63, 49, 62, 51, 22], ⟨147, true, (76277/500000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (76277/500000)⟩, ⟨245, true, (106963/500000)⟩, ⟨356, true, (49551/250000)⟩, ⟨237, true, (53033/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 40, 73, 53, 28], ⟨359, true, (9609/50000)⟩⟩, ⟨.polynomial 9, [65, 46, 60, 53, 22], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 10, [63, 47, 61, 50, 23], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 11, [51, 35, 48, 38, 10], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 12, [71, 79, 49, 88, 63, 82, 29], ⟨236, true, (69211/500000)⟩⟩, ⟨.polynomial 13, [64, 79, 38, 89, 62, 80, 30], ⟨268, true, (1031/10000)⟩⟩, ⟨.polynomial 14, [51, 79, 38, 84, 2, 81, 31], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 15, [11, 79, 55, 89, 74, 82, 22], ⟨36, true, (119983/1000000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (119983/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨268, true, (1031/10000)⟩, ⟨236, true, (69211/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨359, true, (9609/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 80, 51, 0, 60, 83, 17], ⟨46, true, (103177/1000000)⟩⟩, ⟨.polynomial 17, [62, 67, 52, 12, 57, 72, 20], ⟨257, true, (31991/200000)⟩⟩, ⟨.polynomial 18, [88, 65, 12, 90, 85, 75, 24], ⟨36, true, (124357/1000000)⟩⟩, ⟨.polynomial 19, [96, 56, 2, 78, 93, 63, 40], ⟨246, true, (28669/200000)⟩⟩, ⟨.polynomial 20, [96, 57, 87, 79, 94, 60, 41], ⟨256, true, (69211/500000)⟩⟩, ⟨.polynomial 21, [1, 9, 68, 65, 75, 58, 34], ⟨469, true, (18157/125000)⟩⟩, ⟨.polynomial 22, [1, 10, 69, 62, 74, 59, 35], ⟨569, true, (69787/500000)⟩⟩, ⟨.polynomial 23, [55, 20, 88, 65, 91, 62, 43], ⟨379, true, (102609/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (102609/1000000)⟩, ⟨569, true, (69787/500000)⟩, ⟨469, true, (18157/125000)⟩, ⟨256, true, (69211/500000)⟩, ⟨246, true, (28669/200000)⟩, ⟨36, true, (124357/1000000)⟩, ⟨257, true, (31991/200000)⟩, ⟨46, true, (103177/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [102, 58, 94, 79, 100, 66, 38], ⟨47, true, (49177/500000)⟩⟩, ⟨.polynomial 25, [85, 53, 81, 63, 84, 58, 28], ⟨258, true, (143759/500000)⟩⟩, ⟨.polynomial 26, [64, 73, 0, 11, 84, 3, 40], ⟨689, true, (101781/1000000)⟩⟩, ⟨.polynomial 27, [24, 2, 69], ⟨34, true, (45381/125000)⟩⟩, ⟨.polynomial 28, [11, 92, 18], ⟨14, true, (348731/1000000)⟩⟩, ⟨.polynomial 29, [96, 91, 6], ⟨59, true, (162787/500000)⟩⟩, ⟨.polynomial 30, [25, 85, 72], ⟨234, true, (146033/500000)⟩⟩, ⟨.polynomial 31, [18, 82, 68], ⟨123, true, (162211/500000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (162211/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨14, true, (348731/1000000)⟩, ⟨34, true, (45381/125000)⟩, ⟨689, true, (101781/1000000)⟩, ⟨258, true, (143759/500000)⟩, ⟨47, true, (49177/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [19, 79, 17], ⟨239, true, (90647/250000)⟩⟩, ⟨.polynomial 33, [13, 80, 11], ⟨249, true, (381601/1000000)⟩⟩, ⟨.polynomial 34, [13, 85, 23], ⟨125, true, (355817/1000000)⟩⟩, ⟨.polynomial 35, [14, 82, 12], ⟨259, true, (92749/250000)⟩⟩, ⟨.polynomial 36, [18, 82, 62], ⟨258, true, (69191/200000)⟩⟩, ⟨.polynomial 37, [23, 84, 10], ⟨289, true, (297881/1000000)⟩⟩, ⟨.polynomial 38, [80, 14, 67], ⟨349, true, (288609/1000000)⟩⟩, ⟨.polynomial 39, [84], ⟨135, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨349, true, (288609/1000000)⟩, ⟨289, true, (297881/1000000)⟩, ⟨258, true, (69191/200000)⟩, ⟨259, true, (92749/250000)⟩, ⟨125, true, (355817/1000000)⟩, ⟨249, true, (381601/1000000)⟩, ⟨239, true, (90647/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨349, true, (288609/1000000)⟩, ⟨289, true, (297881/1000000)⟩, ⟨258, true, (69191/200000)⟩, ⟨259, true, (92749/250000)⟩, ⟨125, true, (355817/1000000)⟩, ⟨249, true, (381601/1000000)⟩, ⟨239, true, (90647/250000)⟩, ⟨123, true, (162211/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨59, true, (162787/500000)⟩, ⟨14, true, (348731/1000000)⟩, ⟨34, true, (45381/125000)⟩, ⟨47, true, (49177/500000)⟩, ⟨256, true, (69211/500000)⟩, ⟨36, true, (124357/1000000)⟩, ⟨46, true, (103177/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨359, true, (9609/50000)⟩, ⟨147, true, (76277/500000)⟩, ⟨245, true, (106963/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 21, 23, 25, 29, 30, 31, 32, 33, 36, 38, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 91, 95, 96, 98, 101, 102, 103, 104, 107, 109, 110, 113, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [42, 19, 73, 16, 10, 52, 49], ⟨569, true, (140119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [42, 51, 71, 14, 83, 10, 70], ⟨237, true, (58793/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [42, 20, 75, 76, 83, 24, 70], ⟨246, true, (29021/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [43, 21, 76, 77, 15, 66, 65], ⟨346, true, (10337/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [43, 3, 75, 78, 86, 27, 11], ⟨236, true, (30831/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [44, 4, 76, 79, 82, 8, 7], ⟨268, true, (78757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [44, 67, 73, 4, 86, 82, 81], ⟨57, true, (223941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,9, false⟩, [45, 68, 74, 5, 42, 38], ⟨279, false, (735583/1000000)⟩⟩]
def state5 : List Endpoint := [⟨279, false, (735583/1000000)⟩, ⟨57, true, (223941/1000000)⟩, ⟨268, true, (78757/500000)⟩, ⟨236, true, (30831/200000)⟩, ⟨346, true, (10337/31250)⟩, ⟨246, true, (29021/125000)⟩, ⟨237, true, (58793/500000)⟩, ⟨569, true, (140119/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 64, 74, 3, 14, 9, 59], ⟨469, true, (16123/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [45, 65, 75, 4, 14, 68], ⟨156, true, (4991/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [46, 66, 76, 5, 14, 30, 59], ⟨569, true, (36537/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [46, 28, 75, 6, 49, 37], ⟨346, false, (695297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 3, 76, 9, 91, 23, 84], ⟨16, true, (60067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [44, 4, 77, 10, 45, 38], ⟨468, false, (616087/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [44, 4, 80, 28, 81, 67, 35], ⟨467, true, (1609/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [44, 62, 9, 81, 52, 15, 72], ⟨356, false, (316057/500000)⟩⟩]
def state6 : List Endpoint := [⟨356, false, (316057/500000)⟩, ⟨467, true, (1609/15625)⟩, ⟨468, false, (616087/1000000)⟩, ⟨16, true, (60067/500000)⟩, ⟨346, false, (695297/1000000)⟩, ⟨569, true, (36537/250000)⟩, ⟨156, true, (4991/40000)⟩, ⟨469, true, (16123/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [44, 69, 74, 77, 98, 97, 96], ⟨27, true, (62451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [45, 70, 75, 78, 29, 93], ⟨37, true, (4413/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [46, 71, 76, 79, 26, 86, 23], ⟨127, true, (93737/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 64, 69, 4, 28, 14, 88], ⟨237, true, (132281/1000000)⟩⟩, ⟨.polynomial 40, [2, 33, 81], ⟨34, true, (183937/500000)⟩⟩, ⟨.polynomial 41, [36, 8, 77], ⟨13, true, (337491/1000000)⟩⟩, ⟨.polynomial 0, [96, 9, 12], ⟨15, true, (337909/1000000)⟩⟩, ⟨.polynomial 0, [63, 97, 10], ⟨156, false, (55857/125000)⟩⟩]
def state7 : List Endpoint := [⟨156, false, (55857/125000)⟩, ⟨15, true, (337909/1000000)⟩, ⟨13, true, (337491/1000000)⟩, ⟨34, true, (183937/500000)⟩, ⟨237, true, (132281/1000000)⟩, ⟨127, true, (93737/250000)⟩, ⟨37, true, (4413/25000)⟩, ⟨27, true, (62451/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [17, 94, 72], ⟨58, true, (409941/1000000)⟩⟩, ⟨.polynomial 43, [99, 96, 14], ⟨59, true, (83037/250000)⟩⟩, ⟨.polynomial 44, [6, 93, 87], ⟨234, true, (318281/1000000)⟩⟩, ⟨.polynomial 45, [22, 93, 83], ⟨123, true, (68031/200000)⟩⟩, ⟨.polynomial 46, [23, 92, 45], ⟨239, true, (378321/1000000)⟩⟩, ⟨.polynomial 47, [26, 93, 20], ⟨249, true, (243199/500000)⟩⟩, ⟨.polynomial 48, [44, 94, 19], ⟨259, true, (37757/100000)⟩⟩, ⟨.polynomial 49, [107, 18, 9, 105, 71], ⟨36, true, (143969/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (143969/1000000)⟩, ⟨259, true, (37757/100000)⟩, ⟨249, true, (243199/500000)⟩, ⟨239, true, (378321/1000000)⟩, ⟨123, true, (68031/200000)⟩, ⟨234, true, (318281/1000000)⟩, ⟨59, true, (83037/250000)⟩, ⟨58, true, (409941/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (143969/1000000)⟩, ⟨259, true, (37757/100000)⟩, ⟨249, true, (243199/500000)⟩, ⟨239, true, (378321/1000000)⟩, ⟨123, true, (68031/200000)⟩, ⟨234, true, (318281/1000000)⟩, ⟨59, true, (83037/250000)⟩, ⟨58, true, (409941/1000000)⟩, ⟨156, false, (55857/125000)⟩, ⟨15, true, (337909/1000000)⟩, ⟨34, true, (183937/500000)⟩, ⟨237, true, (132281/1000000)⟩, ⟨127, true, (93737/250000)⟩, ⟨27, true, (62451/500000)⟩, ⟨356, false, (316057/500000)⟩, ⟨16, true, (60067/500000)⟩, ⟨346, false, (695297/1000000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨268, true, (78757/500000)⟩, ⟨346, true, (10337/31250)⟩, ⟨246, true, (29021/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨369, true, (65583/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 24, 26, 28, 29, 32, 45, 49, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [10, 57, 72, 60, 29], ⟨37, true, (7099/40000)⟩⟩, ⟨.polynomial 6, [6, 54, 68, 63, 29], ⟨245, true, (219461/1000000)⟩⟩, ⟨.polynomial 50, [74, 55, 11, 64, 23], ⟨45, true, (221489/1000000)⟩⟩, ⟨.polynomial 51, [12, 58, 18, 61, 46], ⟨156, true, (36007/250000)⟩⟩, ⟨.polynomial 11, [62, 50, 59, 52, 12], ⟨139, true, (12959/100000)⟩⟩, ⟨.polynomial 52, [28, 81, 68, 77, 8, 76, 45], ⟨236, true, (162461/1000000)⟩⟩, ⟨.polynomial 14, [61, 12, 52, 78, 1, 77, 47], ⟨369, true, (1397/10000)⟩⟩, ⟨.polynomial 16, [69, 22, 60, 7, 68, 78, 28], ⟨46, true, (140037/1000000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (140037/1000000)⟩, ⟨369, true, (1397/10000)⟩, ⟨236, true, (162461/1000000)⟩, ⟨139, true, (12959/100000)⟩, ⟨156, true, (36007/250000)⟩, ⟨45, true, (221489/1000000)⟩, ⟨245, true, (219461/1000000)⟩, ⟨37, true, (7099/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [70, 20, 61, 19, 66, 74, 36], ⟨257, true, (194191/1000000)⟩⟩, ⟨.polynomial 53, [70, 72, 64, 11, 28, 73, 45], ⟨146, true, (16689/100000)⟩⟩, ⟨.polynomial 20, [86, 65, 81, 14, 84, 68, 53], ⟨256, true, (919/6250)⟩⟩, ⟨.polynomial 21, [31, 6, 74, 72, 13, 66, 48], ⟨469, true, (94691/500000)⟩⟩, ⟨.polynomial 22, [1, 7, 75, 70, 13, 67, 49], ⟨569, true, (19589/125000)⟩⟩, ⟨.polynomial 54, [69, 28, 20, 68, 38, 9, 57], ⟨168, true, (24537/250000)⟩⟩, ⟨.polynomial 55, [86, 59, 85, 68, 14, 61, 28], ⟨78, true, (14099/125000)⟩⟩, ⟨.polynomial 56, [20, 60, 35, 69, 9, 64, 31], ⟨278, true, (19071/200000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (19071/200000)⟩, ⟨78, true, (14099/125000)⟩, ⟨168, true, (24537/250000)⟩, ⟨569, true, (19589/125000)⟩, ⟨469, true, (94691/500000)⟩, ⟨256, true, (919/6250)⟩, ⟨146, true, (16689/100000)⟩, ⟨257, true, (194191/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [15, 38, 76], ⟨34, true, (368829/1000000)⟩⟩, ⟨.polynomial 28, [9, 32, 7], ⟨14, true, (427061/1000000)⟩⟩, ⟨.polynomial 57, [89, 33, 14], ⟨15, true, (178581/500000)⟩⟩, ⟨.polynomial 29, [90, 88, 6], ⟨59, true, (42839/125000)⟩⟩, ⟨.polynomial 31, [14, 85, 75], ⟨123, true, (348461/1000000)⟩⟩, ⟨.polynomial 34, [10, 86, 17], ⟨125, true, (96017/250000)⟩⟩, ⟨.polynomial 35, [11, 85, 9], ⟨259, true, (24797/62500)⟩⟩, ⟨.polynomial 36, [14, 7, 70], ⟨258, true, (191273/500000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (191273/500000)⟩, ⟨259, true, (24797/62500)⟩, ⟨125, true, (96017/250000)⟩, ⟨123, true, (348461/1000000)⟩, ⟨59, true, (42839/125000)⟩, ⟨15, true, (178581/500000)⟩, ⟨14, true, (427061/1000000)⟩, ⟨34, true, (368829/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [89, 42, 10], ⟨128, true, (174331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [68, 80, 40, 25, 6, 83], ⟨156, true, (146741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [68, 16, 41, 18, 104, 31, 5], ⟨236, true, (176451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 1, 42, 98, 104, 25, 94], ⟨246, true, (23483/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [69, 2, 43, 99, 101, 4, 3], ⟨268, true, (18173/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [70, 3, 44, 100, 12, 91, 90], ⟨346, true, (66983/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 90, 96, 41, 106, 102, 27], ⟨57, true, (116709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [67, 24, 94, 4, 70, 58], ⟨346, false, (173353/250000)⟩⟩]
def state12 : List Endpoint := [⟨346, false, (173353/250000)⟩, ⟨57, true, (116709/500000)⟩, ⟨346, true, (66983/200000)⟩, ⟨268, true, (18173/100000)⟩, ⟨246, true, (23483/100000)⟩, ⟨236, true, (176451/1000000)⟩, ⟨156, true, (146741/1000000)⟩, ⟨128, true, (174331/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨346, false, (173353/250000)⟩, ⟨57, true, (116709/500000)⟩, ⟨346, true, (66983/200000)⟩, ⟨268, true, (18173/100000)⟩, ⟨246, true, (23483/100000)⟩, ⟨236, true, (176451/1000000)⟩, ⟨156, true, (146741/1000000)⟩, ⟨259, true, (24797/62500)⟩, ⟨125, true, (96017/250000)⟩, ⟨123, true, (348461/1000000)⟩, ⟨59, true, (42839/125000)⟩, ⟨14, true, (427061/1000000)⟩, ⟨34, true, (368829/1000000)⟩, ⟨78, true, (14099/125000)⟩, ⟨168, true, (24537/250000)⟩, ⟨469, true, (94691/500000)⟩, ⟨256, true, (919/6250)⟩, ⟨46, true, (140037/1000000)⟩, ⟨234, true, (318281/1000000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 24, 37, 45, 49, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [31, 15, 61, 4, 73, 11, 68], ⟨16, true, (25689/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [32, 16, 62, 5, 33, 26], ⟨468, false, (122981/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [32, 8, 65, 18, 66, 52, 25], ⟨467, true, (103597/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [32, 17, 6, 66, 40, 24, 57], ⟨356, false, (631187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [32, 54, 59, 62, 16, 74], ⟨37, true, (177663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [33, 55, 60, 63, 14, 70, 13], ⟨127, true, (395067/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 49, 53, 3, 24, 11, 72], ⟨237, true, (139693/1000000)⟩⟩, ⟨.polynomial 40, [2, 29, 65], ⟨34, true, (369017/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (369017/1000000)⟩, ⟨237, true, (139693/1000000)⟩, ⟨127, true, (395067/1000000)⟩, ⟨37, true, (177663/1000000)⟩, ⟨356, false, (631187/1000000)⟩, ⟨467, true, (103597/1000000)⟩, ⟨468, false, (122981/200000)⟩, ⟨16, true, (25689/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [77, 7, 14], ⟨15, true, (184093/500000)⟩⟩, ⟨.polynomial 0, [48, 78, 8], ⟨156, false, (87709/200000)⟩⟩, ⟨.polynomial 42, [11, 23, 55], ⟨58, true, (43921/100000)⟩⟩, ⟨.polynomial 44, [4, 75, 69], ⟨234, true, (325693/1000000)⟩⟩, ⟨.polynomial 45, [17, 75, 65], ⟨123, true, (362451/1000000)⟩⟩, ⟨.polynomial 47, [17, 74, 28], ⟨249, true, (129303/250000)⟩⟩, ⟨.polynomial 59, [30, 77, 20], ⟨125, true, (386781/1000000)⟩⟩, ⟨.polynomial 2, [7, 70, 85, 73, 43], ⟨37, true, (177701/1000000)⟩⟩]
def state14 : List Endpoint := [⟨37, true, (177701/1000000)⟩, ⟨125, true, (386781/1000000)⟩, ⟨249, true, (129303/250000)⟩, ⟨123, true, (362451/1000000)⟩, ⟨234, true, (325693/1000000)⟩, ⟨58, true, (43921/100000)⟩, ⟨156, false, (87709/200000)⟩, ⟨15, true, (184093/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [4, 67, 81, 76, 43], ⟨245, true, (44101/200000)⟩⟩, ⟨.polynomial 50, [87, 68, 8, 77, 38], ⟨45, true, (46641/200000)⟩⟩, ⟨.polynomial 51, [9, 71, 17, 74, 59], ⟨156, true, (38741/250000)⟩⟩, ⟨.polynomial 11, [75, 63, 72, 65, 9], ⟨139, true, (66023/500000)⟩⟩, ⟨.polynomial 14, [73, 30, 64, 90, 0, 89, 59], ⟨369, true, (28307/200000)⟩⟩, ⟨.polynomial 60, [9, 20, 80, 93, 8, 38, 54], ⟨36, true, (2536/15625)⟩⟩, ⟨.polynomial 16, [82, 21, 73, 0, 81, 91, 43], ⟨46, true, (73197/500000)⟩⟩, ⟨.polynomial 17, [83, 17, 74, 16, 79, 87, 50], ⟨257, true, (201639/1000000)⟩⟩]
def state15 : List Endpoint := [⟨257, true, (201639/1000000)⟩, ⟨46, true, (73197/500000)⟩, ⟨36, true, (2536/15625)⟩, ⟨369, true, (28307/200000)⟩, ⟨139, true, (66023/500000)⟩, ⟨156, true, (38741/250000)⟩, ⟨45, true, (46641/200000)⟩, ⟨245, true, (44101/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 53, [83, 85, 77, 10, 26, 86, 59], ⟨146, true, (85603/500000)⟩⟩, ⟨.polynomial 20, [99, 78, 94, 12, 97, 81, 66], ⟨256, true, (75091/500000)⟩⟩, ⟨.polynomial 21, [30, 6, 87, 85, 12, 79, 62], ⟨469, true, (195121/1000000)⟩⟩, ⟨.polynomial 22, [1, 7, 88, 83, 34, 80, 63], ⟨569, true, (16059/100000)⟩⟩, ⟨.polynomial 61, [84, 92, 13, 86, 15, 78, 65], ⟨147, true, (78977/500000)⟩⟩, ⟨.polynomial 54, [83, 28, 18, 82, 53, 10, 71], ⟨168, true, (52573/500000)⟩⟩, ⟨.polynomial 55, [100, 73, 99, 82, 8, 75, 26], ⟨78, true, (115659/1000000)⟩⟩, ⟨.polynomial 56, [19, 74, 35, 83, 36, 78, 31], ⟨278, true, (49421/500000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (49421/500000)⟩, ⟨78, true, (115659/1000000)⟩, ⟨168, true, (52573/500000)⟩, ⟨147, true, (78977/500000)⟩, ⟨569, true, (16059/100000)⟩, ⟨469, true, (195121/1000000)⟩, ⟨256, true, (75091/500000)⟩, ⟨146, true, (85603/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [16, 54, 90], ⟨34, true, (73811/200000)⟩⟩, ⟨.polynomial 28, [10, 32, 8], ⟨14, true, (89209/200000)⟩⟩, ⟨.polynomial 57, [103, 33, 15], ⟨15, true, (376409/1000000)⟩⟩, ⟨.polynomial 29, [104, 102, 7], ⟨59, true, (34659/100000)⟩⟩, ⟨.polynomial 34, [10, 99, 17], ⟨125, true, (199073/500000)⟩⟩, ⟨.polynomial 35, [11, 98, 9], ⟨259, true, (100943/250000)⟩⟩, ⟨.polynomial 36, [14, 6, 83], ⟨258, true, (393481/1000000)⟩⟩, ⟨.polynomial 58, [102, 42, 9], ⟨128, true, (94969/250000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (94969/250000)⟩, ⟨258, true, (393481/1000000)⟩, ⟨259, true, (100943/250000)⟩, ⟨125, true, (199073/500000)⟩, ⟨59, true, (34659/100000)⟩, ⟨15, true, (376409/1000000)⟩, ⟨14, true, (89209/200000)⟩, ⟨34, true, (73811/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨128, true, (94969/250000)⟩, ⟨258, true, (393481/1000000)⟩, ⟨259, true, (100943/250000)⟩, ⟨125, true, (199073/500000)⟩, ⟨59, true, (34659/100000)⟩, ⟨15, true, (376409/1000000)⟩, ⟨14, true, (89209/200000)⟩, ⟨34, true, (73811/200000)⟩, ⟨78, true, (115659/1000000)⟩, ⟨168, true, (52573/500000)⟩, ⟨147, true, (78977/500000)⟩, ⟨469, true, (195121/1000000)⟩, ⟨256, true, (75091/500000)⟩, ⟨146, true, (85603/500000)⟩, ⟨46, true, (73197/500000)⟩, ⟨36, true, (2536/15625)⟩, ⟨369, true, (28307/200000)⟩, ⟨45, true, (46641/200000)⟩, ⟨245, true, (44101/200000)⟩, ⟨123, true, (362451/1000000)⟩, ⟨234, true, (325693/1000000)⟩, ⟨237, true, (139693/1000000)⟩, ⟨16, true, (25689/200000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 27, 28, 33, 39, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [44, 56, 22, 15, 5, 59], ⟨156, true, (156123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [44, 14, 23, 15, 80, 21, 20], ⟨236, true, (92539/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [44, 1, 24, 74, 80, 20, 70], ⟨246, true, (23561/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [45, 2, 25, 75, 77, 4, 3], ⟨268, true, (95951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [46, 3, 26, 76, 11, 67, 66], ⟨346, true, (67249/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [46, 66, 72, 26, 82, 78, 22], ⟨57, true, (47287/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [44, 22, 70, 4, 47, 35], ⟨346, false, (346503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 18, 71, 4, 83, 13, 78], ⟨16, true, (130459/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (130459/1000000)⟩, ⟨346, false, (346503/500000)⟩, ⟨57, true, (47287/200000)⟩, ⟨346, true, (67249/200000)⟩, ⟨268, true, (95951/500000)⟩, ⟨246, true, (23561/100000)⟩, ⟨236, true, (92539/500000)⟩, ⟨156, true, (156123/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [42, 19, 72, 5, 43, 36], ⟨468, false, (76833/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [42, 8, 75, 21, 76, 62, 19], ⟨467, true, (20961/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [42, 19, 6, 76, 50, 35, 67], ⟨356, false, (315399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [42, 64, 69, 72, 18, 84], ⟨37, true, (44427/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [43, 65, 70, 73, 31, 80, 15], ⟨127, true, (101577/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 59, 63, 3, 33, 11, 82], ⟨237, true, (71069/500000)⟩⟩, ⟨.polynomial 62, [16, 52], ⟨359, true, (7481/31250)⟩⟩, ⟨.polynomial 40, [3, 41, 76], ⟨34, true, (184531/500000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (184531/500000)⟩, ⟨359, true, (7481/31250)⟩, ⟨237, true, (71069/500000)⟩, ⟨127, true, (101577/250000)⟩, ⟨37, true, (44427/250000)⟩, ⟨356, false, (315399/500000)⟩, ⟨467, true, (20961/200000)⟩, ⟨468, false, (76833/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [88, 8, 15], ⟨15, true, (189791/500000)⟩⟩, ⟨.polynomial 0, [59, 89, 9], ⟨156, false, (436531/1000000)⟩⟩, ⟨.polynomial 42, [12, 26, 66], ⟨58, true, (222547/500000)⟩⟩, ⟨.polynomial 44, [5, 86, 80], ⟨234, true, (164069/500000)⟩⟩, ⟨.polynomial 45, [18, 86, 76], ⟨123, true, (185539/500000)⟩⟩, ⟨.polynomial 46, [19, 85, 37], ⟨239, true, (419613/1000000)⟩⟩, ⟨.polynomial 47, [19, 86, 33], ⟨249, true, (523731/1000000)⟩⟩, ⟨.polynomial 59, [35, 89, 22], ⟨125, true, (79861/200000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (79861/200000)⟩, ⟨249, true, (523731/1000000)⟩, ⟨239, true, (419613/1000000)⟩, ⟨123, true, (185539/500000)⟩, ⟨234, true, (164069/500000)⟩, ⟨58, true, (222547/500000)⟩, ⟨156, false, (436531/1000000)⟩, ⟨15, true, (189791/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [8, 82, 97, 85, 55], ⟨37, true, (17771/100000)⟩⟩, ⟨.polynomial 6, [5, 79, 93, 88, 55], ⟨245, true, (4417/20000)⟩⟩, ⟨.polynomial 50, [99, 80, 9, 89, 51], ⟨45, true, (47523/200000)⟩⟩, ⟨.polynomial 51, [10, 83, 19, 86, 71], ⟨156, true, (79093/500000)⟩⟩, ⟨.polynomial 11, [87, 75, 84, 77, 10], ⟨139, true, (26531/200000)⟩⟩, ⟨.polynomial 14, [85, 33, 76, 102, 0, 101, 71], ⟨369, true, (142167/1000000)⟩⟩, ⟨.polynomial 60, [10, 22, 92, 105, 9, 44, 66], ⟨36, true, (83743/500000)⟩⟩, ⟨.polynomial 16, [94, 23, 85, 0, 93, 103, 56], ⟨46, true, (148061/1000000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (148061/1000000)⟩, ⟨36, true, (83743/500000)⟩, ⟨369, true, (142167/1000000)⟩, ⟨139, true, (26531/200000)⟩, ⟨156, true, (79093/500000)⟩, ⟨45, true, (47523/200000)⟩, ⟨245, true, (4417/20000)⟩, ⟨37, true, (17771/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [95, 19, 86, 18, 91, 99, 62], ⟨257, true, (102781/500000)⟩⟩, ⟨.polynomial 53, [95, 97, 89, 10, 28, 98, 71], ⟨146, true, (10761/62500)⟩⟩, ⟨.polynomial 20, [111, 90, 106, 13, 109, 93, 78], ⟨256, true, (151397/1000000)⟩⟩, ⟨.polynomial 21, [32, 6, 99, 97, 12, 91, 74], ⟨469, true, (196413/1000000)⟩⟩, ⟨.polynomial 22, [1, 7, 100, 95, 38, 92, 75], ⟨569, true, (80981/500000)⟩⟩, ⟨.polynomial 63, [89, 23, 39, 98, 14, 95, 74], ⟨379, true, (37603/250000)⟩⟩, ⟨.polynomial 61, [97, 105, 14, 99, 17, 91, 78], ⟨147, true, (80283/500000)⟩⟩, ⟨.polynomial 64, [24, 106, 41, 100, 17, 92, 79], ⟨479, true, (131261/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (131261/1000000)⟩, ⟨147, true, (80283/500000)⟩, ⟨379, true, (37603/250000)⟩, ⟨569, true, (80981/500000)⟩, ⟨469, true, (196413/1000000)⟩, ⟨256, true, (151397/1000000)⟩, ⟨146, true, (10761/62500)⟩, ⟨257, true, (102781/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (131261/1000000)⟩, ⟨147, true, (80283/500000)⟩, ⟨379, true, (37603/250000)⟩, ⟨569, true, (80981/500000)⟩, ⟨469, true, (196413/1000000)⟩, ⟨256, true, (151397/1000000)⟩, ⟨146, true, (10761/62500)⟩, ⟨257, true, (102781/500000)⟩, ⟨46, true, (148061/1000000)⟩, ⟨36, true, (83743/500000)⟩, ⟨369, true, (142167/1000000)⟩, ⟨156, true, (79093/500000)⟩, ⟨45, true, (47523/200000)⟩, ⟨245, true, (4417/20000)⟩, ⟨37, true, (17771/100000)⟩, ⟨123, true, (185539/500000)⟩, ⟨234, true, (164069/500000)⟩, ⟨58, true, (222547/500000)⟩, ⟨237, true, (71069/500000)⟩, ⟨356, false, (315399/500000)⟩, ⟨16, true, (130459/1000000)⟩, ⟨346, false, (346503/500000)⟩, ⟨268, true, (95951/500000)⟩, ⟨246, true, (23561/100000)⟩, ⟨236, true, (92539/500000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 20, 21, 26, 29, 32, 33, 36, 37, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [59, 20, 17, 58, 29, 11, 47], ⟨168, true, (53389/500000)⟩⟩, ⟨.polynomial 55, [76, 49, 75, 58, 10, 51, 20], ⟨78, true, (58247/500000)⟩⟩, ⟨.polynomial 56, [18, 50, 25, 59, 26, 54, 23], ⟨278, true, (10049/100000)⟩⟩, ⟨.polynomial 27, [17, 31, 66], ⟨34, true, (46133/125000)⟩⟩, ⟨.polynomial 65, [13, 24, 62], ⟨13, true, (78189/200000)⟩⟩, ⟨.polynomial 28, [13, 25, 11], ⟨14, true, (56337/125000)⟩⟩, ⟨.polynomial 66, [14, 78, 10], ⟨49, true, (218737/500000)⟩⟩, ⟨.polynomial 57, [81, 27, 18], ⟨15, true, (76329/200000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (76329/200000)⟩, ⟨49, true, (218737/500000)⟩, ⟨14, true, (56337/125000)⟩, ⟨13, true, (78189/200000)⟩, ⟨34, true, (46133/125000)⟩, ⟨278, true, (10049/100000)⟩, ⟨78, true, (58247/500000)⟩, ⟨168, true, (53389/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [82, 80, 11], ⟨59, true, (173981/500000)⟩⟩, ⟨.polynomial 34, [14, 77, 20], ⟨125, true, (402583/1000000)⟩⟩, ⟨.polynomial 35, [15, 76, 13], ⟨259, true, (406359/1000000)⟩⟩, ⟨.polynomial 36, [18, 8, 61], ⟨258, true, (99763/250000)⟩⟩, ⟨.polynomial 58, [80, 34, 11], ⟨128, true, (1224/3125)⟩⟩, ⟨.polynomial 38, [76, 15, 13], ⟨349, true, (374673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 72, 34, 23, 7, 0, 67], ⟨469, true, (98609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [61, 73, 35, 24, 7, 76], ⟨156, true, (158477/1000000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (158477/1000000)⟩, ⟨469, true, (98609/500000)⟩, ⟨349, true, (374673/1000000)⟩, ⟨128, true, (1224/3125)⟩, ⟨258, true, (99763/250000)⟩, ⟨259, true, (406359/1000000)⟩, ⟨125, true, (402583/1000000)⟩, ⟨59, true, (173981/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [61, 22, 36, 24, 97, 32, 31], ⟨236, true, (188417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 1, 37, 91, 97, 30, 87], ⟨246, true, (235821/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [62, 2, 38, 92, 94, 6, 5], ⟨268, true, (3056/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [63, 3, 39, 93, 15, 84, 83], ⟨346, true, (336569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [63, 83, 89, 38, 99, 95, 32], ⟨57, true, (47521/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [61, 31, 87, 4, 64, 52], ⟨346, false, (692867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 7, 88, 4, 100, 16, 95], ⟨16, true, (130953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [59, 8, 89, 5, 60, 53], ⟨468, false, (38411/62500)⟩⟩]
def state25 : List Endpoint := [⟨468, false, (38411/62500)⟩, ⟨16, true, (130953/1000000)⟩, ⟨346, false, (692867/1000000)⟩, ⟨57, true, (47521/200000)⟩, ⟨346, true, (336569/1000000)⟩, ⟨268, true, (3056/15625)⟩, ⟨246, true, (235821/1000000)⟩, ⟨236, true, (188417/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [59, 8, 92, 29, 93, 79, 25], ⟨467, true, (105379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [59, 24, 6, 93, 67, 52, 84], ⟨356, false, (630657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [59, 81, 86, 89, 21, 20, 18], ⟨17, true, (397137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 82, 87, 90, 42, 97, 17], ⟨127, true, (412401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [61, 83, 88, 91, 38, 13, 31], ⟨679, true, (78483/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 77, 81, 4, 45, 12, 100], ⟨237, true, (7151/50000)⟩⟩, ⟨.polynomial 62, [19, 70], ⟨359, true, (120463/500000)⟩⟩, ⟨.polynomial 0, [105, 8, 15], ⟨15, true, (38243/100000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (38243/100000)⟩, ⟨359, true, (120463/500000)⟩, ⟨237, true, (7151/50000)⟩, ⟨679, true, (78483/500000)⟩, ⟨127, true, (412401/1000000)⟩, ⟨17, true, (397137/1000000)⟩, ⟨356, false, (630657/1000000)⟩, ⟨467, true, (105379/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨15, true, (38243/100000)⟩, ⟨359, true, (120463/500000)⟩, ⟨237, true, (7151/50000)⟩, ⟨679, true, (78483/500000)⟩, ⟨127, true, (412401/1000000)⟩, ⟨17, true, (397137/1000000)⟩, ⟨356, false, (630657/1000000)⟩, ⟨16, true, (130953/1000000)⟩, ⟨346, false, (692867/1000000)⟩, ⟨57, true, (47521/200000)⟩, ⟨346, true, (336569/1000000)⟩, ⟨268, true, (3056/15625)⟩, ⟨246, true, (235821/1000000)⟩, ⟨236, true, (188417/1000000)⟩, ⟨156, true, (158477/1000000)⟩, ⟨469, true, (98609/500000)⟩, ⟨259, true, (406359/1000000)⟩, ⟨59, true, (173981/500000)⟩, ⟨34, true, (46133/125000)⟩, ⟨78, true, (58247/500000)⟩, ⟨256, true, (151397/1000000)⟩, ⟨46, true, (148061/1000000)⟩, ⟨369, true, (142167/1000000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 28, 30, 37, 40, 42, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [42, 72, 7], ⟨156, false, (436037/1000000)⟩⟩, ⟨.polynomial 42, [10, 20, 49], ⟨58, true, (447099/1000000)⟩⟩, ⟨.polynomial 44, [4, 69, 63], ⟨234, true, (16451/50000)⟩⟩, ⟨.polynomial 45, [16, 69, 59], ⟨123, true, (374417/1000000)⟩⟩, ⟨.polynomial 46, [17, 68, 26], ⟨239, true, (13237/31250)⟩⟩, ⟨.polynomial 47, [17, 69, 20], ⟨249, true, (526039/1000000)⟩⟩, ⟨.polynomial 59, [26, 72, 20], ⟨125, true, (201437/500000)⟩⟩, ⟨.polynomial 6, [4, 61, 75, 70, 37], ⟨245, true, (110487/500000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (110487/500000)⟩, ⟨125, true, (201437/500000)⟩, ⟨249, true, (526039/1000000)⟩, ⟨239, true, (13237/31250)⟩, ⟨123, true, (374417/1000000)⟩, ⟨234, true, (16451/50000)⟩, ⟨58, true, (447099/1000000)⟩, ⟨156, false, (436037/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [81, 62, 8, 71, 33], ⟨45, true, (238717/1000000)⟩⟩, ⟨.polynomial 51, [9, 65, 16, 68, 53], ⟨156, true, (19873/125000)⟩⟩, ⟨.polynomial 11, [69, 57, 66, 59, 9], ⟨139, true, (66403/500000)⟩⟩, ⟨.polynomial 14, [67, 28, 58, 84, 0, 83, 53], ⟨369, true, (71191/500000)⟩⟩, ⟨.polynomial 60, [9, 19, 74, 87, 8, 33, 48], ⟨36, true, (169073/1000000)⟩⟩, ⟨.polynomial 16, [76, 20, 67, 0, 75, 85, 38], ⟨46, true, (37131/250000)⟩⟩, ⟨.polynomial 17, [77, 18, 68, 16, 73, 81, 44], ⟨257, true, (103813/500000)⟩⟩, ⟨.polynomial 53, [77, 79, 71, 9, 25, 80, 53], ⟨146, true, (172501/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (172501/1000000)⟩, ⟨257, true, (103813/500000)⟩, ⟨46, true, (37131/250000)⟩, ⟨36, true, (169073/1000000)⟩, ⟨369, true, (71191/500000)⟩, ⟨139, true, (66403/500000)⟩, ⟨156, true, (19873/125000)⟩, ⟨45, true, (238717/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [93, 72, 88, 12, 91, 75, 60], ⟨256, true, (37967/250000)⟩⟩, ⟨.polynomial 22, [0, 6, 81, 76, 33, 73, 56], ⟨569, true, (20307/125000)⟩⟩, ⟨.polynomial 63, [70, 20, 34, 79, 12, 76, 55], ⟨379, true, (18903/125000)⟩⟩, ⟨.polynomial 61, [78, 86, 12, 80, 15, 72, 59], ⟨147, true, (8071/50000)⟩⟩, ⟨.polynomial 64, [21, 87, 36, 81, 15, 73, 60], ⟨479, true, (6613/50000)⟩⟩, ⟨.polynomial 54, [78, 28, 19, 77, 48, 11, 66], ⟨168, true, (107239/1000000)⟩⟩, ⟨.polynomial 55, [95, 68, 94, 77, 9, 70, 28], ⟨78, true, (58377/500000)⟩⟩, ⟨.polynomial 56, [20, 69, 35, 78, 36, 73, 31], ⟨278, true, (20221/200000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (20221/200000)⟩, ⟨78, true, (58377/500000)⟩, ⟨168, true, (107239/1000000)⟩, ⟨479, true, (6613/50000)⟩, ⟨147, true, (8071/50000)⟩, ⟨379, true, (18903/125000)⟩, ⟨569, true, (20307/125000)⟩, ⟨256, true, (37967/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [11, 31, 80], ⟨13, true, (196513/500000)⟩⟩, ⟨.polynomial 28, [11, 32, 9], ⟨14, true, (225989/500000)⟩⟩, ⟨.polynomial 66, [12, 96, 41], ⟨49, true, (219371/500000)⟩⟩, ⟨.polynomial 57, [99, 34, 17], ⟨15, true, (382937/1000000)⟩⟩, ⟨.polynomial 29, [100, 98, 10], ⟨59, true, (43557/125000)⟩⟩, ⟨.polynomial 34, [12, 95, 19], ⟨125, true, (100963/250000)⟩⟩, ⟨.polynomial 35, [13, 94, 12], ⟨259, true, (101831/250000)⟩⟩, ⟨.polynomial 36, [16, 7, 79], ⟨258, true, (401731/1000000)⟩⟩]
def state30 : List Endpoint := [⟨258, true, (401731/1000000)⟩, ⟨259, true, (101831/250000)⟩, ⟨125, true, (100963/250000)⟩, ⟨59, true, (43557/125000)⟩, ⟨15, true, (382937/1000000)⟩, ⟨49, true, (219371/500000)⟩, ⟨14, true, (225989/500000)⟩, ⟨13, true, (196513/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [98, 43, 10], ⟨128, true, (395823/1000000)⟩⟩, ⟨.polynomial 38, [94, 14, 12], ⟨349, true, (94121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [78, 90, 41, 21, 7, 0, 85], ⟨469, true, (98983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [79, 91, 42, 22, 7, 94], ⟨156, true, (31811/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 20, 43, 22, 115, 33, 32], ⟨236, true, (94777/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 1, 44, 109, 115, 29, 105], ⟨246, true, (235881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [80, 2, 45, 110, 61, 23, 42], ⟨267, true, (181827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [81, 3, 46, 111, 113, 7, 6], ⟨268, true, (3077/15625)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (3077/15625)⟩, ⟨267, true, (181827/1000000)⟩, ⟨246, true, (235881/1000000)⟩, ⟨236, true, (94777/500000)⟩, ⟨156, true, (31811/200000)⟩, ⟨469, true, (98983/500000)⟩, ⟨349, true, (94121/250000)⟩, ⟨128, true, (395823/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨268, true, (3077/15625)⟩, ⟨267, true, (181827/1000000)⟩, ⟨246, true, (235881/1000000)⟩, ⟨236, true, (94777/500000)⟩, ⟨156, true, (31811/200000)⟩, ⟨469, true, (98983/500000)⟩, ⟨259, true, (101831/250000)⟩, ⟨125, true, (100963/250000)⟩, ⟨59, true, (43557/125000)⟩, ⟨15, true, (382937/1000000)⟩, ⟨14, true, (225989/500000)⟩, ⟨13, true, (196513/500000)⟩, ⟨78, true, (58377/500000)⟩, ⟨168, true, (107239/1000000)⟩, ⟨147, true, (8071/50000)⟩, ⟨569, true, (20307/125000)⟩, ⟨256, true, (37967/250000)⟩, ⟨46, true, (37131/250000)⟩, ⟨369, true, (71191/500000)⟩, ⟨45, true, (238717/1000000)⟩, ⟨123, true, (374417/1000000)⟩, ⟨234, true, (16451/50000)⟩, ⟨237, true, (7151/50000)⟩, ⟨679, true, (78483/500000)⟩, ⟨17, true, (397137/1000000)⟩, ⟨16, true, (130953/1000000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 14, 15, 17, 18, 20, 22, 23, 26, 28, 31, 36, 37, 42, 43, 45, 47, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [46, 4, 25, 76, 26, 67, 66], ⟨346, true, (336647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [46, 66, 72, 23, 82, 78, 20], ⟨57, true, (23793/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [44, 20, 70, 5, 47, 35], ⟨346, false, (692819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [41, 8, 71, 5, 42, 35], ⟨468, false, (122909/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [41, 8, 74, 20, 75, 61, 18], ⟨467, true, (52787/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [41, 18, 5, 75, 49, 34, 66], ⟨356, false, (315303/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [34, 29, 74, 7, 86, 30, 81], ⟨16, true, (32863/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [42, 64, 69, 72, 18, 17, 16], ⟨17, true, (398583/1000000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (398583/1000000)⟩, ⟨16, true, (32863/250000)⟩, ⟨356, false, (315303/500000)⟩, ⟨467, true, (52787/500000)⟩, ⟨468, false, (122909/200000)⟩, ⟨346, false, (692819/1000000)⟩, ⟨57, true, (23793/100000)⟩, ⟨346, true, (336647/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [43, 65, 70, 73, 28, 80, 15], ⟨127, true, (41467/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [44, 66, 71, 74, 27, 14, 24], ⟨679, true, (78671/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 60, 64, 5, 31, 13, 83], ⟨237, true, (4479/31250)⟩⟩, ⟨.polynomial 62, [17, 53], ⟨359, true, (120749/500000)⟩⟩, ⟨.polynomial 0, [88, 5, 16], ⟨15, true, (383507/1000000)⟩⟩, ⟨.polynomial 0, [59, 89, 6], ⟨156, false, (217769/500000)⟩⟩, ⟨.polynomial 42, [12, 26, 66], ⟨58, true, (111921/250000)⟩⟩, ⟨.polynomial 44, [4, 86, 80], ⟨234, true, (20583/62500)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (20583/62500)⟩, ⟨58, true, (111921/250000)⟩, ⟨156, false, (217769/500000)⟩, ⟨15, true, (383507/1000000)⟩, ⟨359, true, (120749/500000)⟩, ⟨237, true, (4479/31250)⟩, ⟨679, true, (78671/500000)⟩, ⟨127, true, (41467/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [19, 86, 76], ⟨123, true, (187777/500000)⟩⟩, ⟨.polynomial 46, [20, 85, 35], ⟨239, true, (53117/125000)⟩⟩, ⟨.polynomial 47, [20, 86, 23], ⟨249, true, (526847/1000000)⟩⟩, ⟨.polynomial 59, [35, 89, 23], ⟨125, true, (403923/1000000)⟩⟩, ⟨.polynomial 6, [4, 78, 92, 87, 54], ⟨245, true, (110509/500000)⟩⟩, ⟨.polynomial 50, [98, 79, 8, 88, 50], ⟨45, true, (119567/500000)⟩⟩, ⟨.polynomial 51, [9, 82, 15, 85, 70], ⟨156, true, (9971/62500)⟩⟩, ⟨.polynomial 11, [86, 74, 83, 76, 9], ⟨139, true, (66479/500000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (66479/500000)⟩, ⟨156, true, (9971/62500)⟩, ⟨45, true, (119567/500000)⟩, ⟨245, true, (110509/500000)⟩, ⟨125, true, (403923/1000000)⟩, ⟨249, true, (526847/1000000)⟩, ⟨239, true, (53117/125000)⟩, ⟨123, true, (187777/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [84, 32, 75, 101, 0, 100, 70], ⟨369, true, (142473/1000000)⟩⟩, ⟨.polynomial 60, [9, 18, 91, 104, 8, 42, 65], ⟨36, true, (169697/1000000)⟩⟩, ⟨.polynomial 16, [93, 19, 84, 0, 92, 102, 55], ⟨46, true, (18603/125000)⟩⟩, ⟨.polynomial 17, [94, 18, 85, 16, 90, 98, 61], ⟨257, true, (208391/1000000)⟩⟩, ⟨.polynomial 53, [94, 96, 88, 9, 27, 97, 70], ⟨146, true, (17261/100000)⟩⟩, ⟨.polynomial 20, [110, 89, 105, 12, 108, 92, 77], ⟨256, true, (38007/250000)⟩⟩, ⟨.polynomial 22, [0, 6, 98, 93, 36, 90, 73], ⟨569, true, (162659/1000000)⟩⟩, ⟨.polynomial 63, [87, 20, 37, 96, 12, 93, 72], ⟨379, true, (151517/1000000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (151517/1000000)⟩, ⟨569, true, (162659/1000000)⟩, ⟨256, true, (38007/250000)⟩, ⟨146, true, (17261/100000)⟩, ⟨257, true, (208391/1000000)⟩, ⟨46, true, (18603/125000)⟩, ⟨36, true, (169697/1000000)⟩, ⟨369, true, (142473/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 61, [95, 103, 12, 97, 15, 89, 76], ⟨147, true, (16169/100000)⟩⟩, ⟨.polynomial 64, [21, 104, 39, 98, 15, 90, 77], ⟨479, true, (132617/1000000)⟩⟩, ⟨.polynomial 54, [95, 27, 19, 94, 65, 11, 83], ⟨168, true, (107523/1000000)⟩⟩, ⟨.polynomial 55, [112, 85, 111, 94, 9, 87, 29], ⟨78, true, (14607/125000)⟩⟩, ⟨.polynomial 56, [20, 86, 38, 95, 39, 90, 33], ⟨278, true, (20263/200000)⟩⟩, ⟨.polynomial 65, [11, 30, 97], ⟨13, true, (394149/1000000)⟩⟩, ⟨.polynomial 28, [11, 31, 9], ⟨14, true, (226443/500000)⟩⟩, ⟨.polynomial 66, [12, 113, 44], ⟨49, true, (43979/100000)⟩⟩]
def state36 : List Endpoint := [⟨49, true, (43979/100000)⟩, ⟨14, true, (226443/500000)⟩, ⟨13, true, (394149/1000000)⟩, ⟨278, true, (20263/200000)⟩, ⟨78, true, (14607/125000)⟩, ⟨168, true, (107523/1000000)⟩, ⟨479, true, (132617/1000000)⟩, ⟨147, true, (16169/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨49, true, (43979/100000)⟩, ⟨14, true, (226443/500000)⟩, ⟨13, true, (394149/1000000)⟩, ⟨278, true, (20263/200000)⟩, ⟨78, true, (14607/125000)⟩, ⟨168, true, (107523/1000000)⟩, ⟨479, true, (132617/1000000)⟩, ⟨147, true, (16169/100000)⟩, ⟨379, true, (151517/1000000)⟩, ⟨569, true, (162659/1000000)⟩, ⟨256, true, (38007/250000)⟩, ⟨146, true, (17261/100000)⟩, ⟨257, true, (208391/1000000)⟩, ⟨46, true, (18603/125000)⟩, ⟨36, true, (169697/1000000)⟩, ⟨369, true, (142473/1000000)⟩, ⟨156, true, (9971/62500)⟩, ⟨45, true, (119567/500000)⟩, ⟨245, true, (110509/500000)⟩, ⟨123, true, (187777/500000)⟩, ⟨234, true, (20583/62500)⟩, ⟨237, true, (4479/31250)⟩, ⟨679, true, (78671/500000)⟩, ⟨127, true, (41467/100000)⟩, ⟨17, true, (398583/1000000)⟩, ⟨16, true, (32863/250000)⟩, ⟨268, true, (3077/15625)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 24, 29, 30, 31, 32, 33, 40, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [77, 25, 16], ⟨15, true, (95997/250000)⟩⟩, ⟨.polynomial 29, [78, 76, 10], ⟨59, true, (348659/1000000)⟩⟩, ⟨.polynomial 34, [12, 73, 18], ⟨125, true, (101141/250000)⟩⟩, ⟨.polynomial 35, [13, 72, 12], ⟨259, true, (407687/1000000)⟩⟩, ⟨.polynomial 36, [16, 7, 57], ⟨258, true, (201353/500000)⟩⟩, ⟨.polynomial 58, [76, 31, 10], ⟨128, true, (397451/1000000)⟩⟩, ⟨.polynomial 38, [72, 14, 12], ⟨349, true, (188567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 68, 32, 21, 7, 0, 63], ⟨469, true, (99229/500000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (99229/500000)⟩, ⟨349, true, (188567/500000)⟩, ⟨128, true, (397451/1000000)⟩, ⟨258, true, (201353/500000)⟩, ⟨259, true, (407687/1000000)⟩, ⟨125, true, (101141/250000)⟩, ⟨59, true, (348659/1000000)⟩, ⟨15, true, (95997/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [57, 69, 33, 22, 7, 72], ⟨156, true, (39901/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [57, 20, 34, 22, 93, 29, 28], ⟨236, true, (190101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 1, 35, 87, 93, 28, 83], ⟨246, true, (9437/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [58, 2, 36, 88, 39, 23, 34], ⟨267, true, (91181/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [59, 3, 37, 89, 91, 7, 6], ⟨268, true, (39517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [60, 4, 38, 90, 40, 81, 80], ⟨346, true, (168361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 80, 86, 35, 96, 92, 31], ⟨57, true, (238051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [58, 30, 84, 5, 61, 49], ⟨346, false, (692799/1000000)⟩⟩]
def state38 : List Endpoint := [⟨346, false, (692799/1000000)⟩, ⟨57, true, (238051/1000000)⟩, ⟨346, true, (168361/500000)⟩, ⟨268, true, (39517/200000)⟩, ⟨267, true, (91181/500000)⟩, ⟨246, true, (9437/40000)⟩, ⟨236, true, (190101/1000000)⟩, ⟨156, true, (39901/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [55, 8, 85, 5, 56, 49], ⟨468, false, (153631/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 8, 88, 27, 89, 75, 24], ⟨467, true, (105637/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [55, 23, 5, 89, 63, 48, 80], ⟨356, false, (31529/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [48, 41, 88, 7, 100, 43, 95], ⟨16, true, (65817/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [56, 78, 83, 86, 22, 21, 19], ⟨17, true, (19981/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 79, 84, 87, 40, 94, 18], ⟨127, true, (207749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 80, 85, 88, 37, 14, 31], ⟨679, true, (78767/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 74, 78, 5, 43, 13, 97], ⟨237, true, (7173/50000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (7173/50000)⟩, ⟨679, true, (78767/500000)⟩, ⟨127, true, (207749/500000)⟩, ⟨17, true, (19981/50000)⟩, ⟨16, true, (65817/500000)⟩, ⟨356, false, (31529/50000)⟩, ⟨467, true, (105637/1000000)⟩, ⟨468, false, (153631/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [20, 67], ⟨359, true, (120857/500000)⟩⟩, ⟨.polynomial 0, [102, 5, 16], ⟨15, true, (192119/500000)⟩⟩, ⟨.polynomial 0, [73, 103, 6], ⟨156, false, (108839/250000)⟩⟩, ⟨.polynomial 42, [12, 31, 80], ⟨58, true, (447907/1000000)⟩⟩, ⟨.polynomial 44, [4, 100, 94], ⟨234, true, (16473/50000)⟩⟩, ⟨.polynomial 45, [19, 100, 90], ⟨123, true, (376101/1000000)⟩⟩, ⟨.polynomial 46, [20, 99, 45], ⟨239, true, (212787/500000)⟩⟩, ⟨.polynomial 47, [20, 100, 23], ⟨249, true, (527383/1000000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (527383/1000000)⟩, ⟨239, true, (212787/500000)⟩, ⟨123, true, (376101/1000000)⟩, ⟨234, true, (16473/50000)⟩, ⟨58, true, (447907/1000000)⟩, ⟨156, false, (108839/250000)⟩, ⟨15, true, (192119/500000)⟩, ⟨359, true, (120857/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨249, true, (527383/1000000)⟩, ⟨239, true, (212787/500000)⟩, ⟨123, true, (376101/1000000)⟩, ⟨234, true, (16473/50000)⟩, ⟨58, true, (447907/1000000)⟩, ⟨156, false, (108839/250000)⟩, ⟨15, true, (192119/500000)⟩, ⟨359, true, (120857/500000)⟩, ⟨237, true, (7173/50000)⟩, ⟨679, true, (78767/500000)⟩, ⟨127, true, (207749/500000)⟩, ⟨17, true, (19981/50000)⟩, ⟨16, true, (65817/500000)⟩, ⟨356, false, (31529/50000)⟩, ⟨346, false, (692799/1000000)⟩, ⟨346, true, (168361/500000)⟩, ⟨268, true, (39517/200000)⟩, ⟨246, true, (9437/40000)⟩, ⟨236, true, (190101/1000000)⟩, ⟨156, true, (39901/250000)⟩, ⟨469, true, (99229/500000)⟩, ⟨259, true, (407687/1000000)⟩, ⟨59, true, (348659/1000000)⟩, ⟨256, true, (38007/250000)⟩, ⟨46, true, (18603/125000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 21, 22, 23, 24, 28, 30, 42, 45, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [23, 69, 19], ⟨125, true, (50579/125000)⟩⟩, ⟨.polynomial 6, [4, 58, 72, 67, 34], ⟨245, true, (55259/250000)⟩⟩, ⟨.polynomial 50, [78, 59, 8, 68, 30], ⟨45, true, (239417/1000000)⟩⟩, ⟨.polynomial 51, [9, 62, 15, 65, 50], ⟨156, true, (31957/200000)⟩⟩, ⟨.polynomial 11, [66, 54, 63, 56, 9], ⟨139, true, (133013/1000000)⟩⟩, ⟨.polynomial 14, [64, 27, 55, 81, 0, 80, 50], ⟨369, true, (142509/1000000)⟩⟩, ⟨.polynomial 60, [9, 18, 71, 84, 8, 30, 45], ⟨36, true, (85003/500000)⟩⟩, ⟨.polynomial 16, [73, 19, 64, 0, 72, 82, 35], ⟨46, true, (37237/250000)⟩⟩]
def state41 : List Endpoint := [⟨46, true, (37237/250000)⟩, ⟨36, true, (85003/500000)⟩, ⟨369, true, (142509/1000000)⟩, ⟨139, true, (133013/1000000)⟩, ⟨156, true, (31957/200000)⟩, ⟨45, true, (239417/1000000)⟩, ⟨245, true, (55259/250000)⟩, ⟨125, true, (50579/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [74, 18, 65, 16, 70, 78, 41], ⟨257, true, (208673/1000000)⟩⟩, ⟨.polynomial 53, [74, 76, 68, 9, 24, 77, 50], ⟨146, true, (86343/500000)⟩⟩, ⟨.polynomial 20, [90, 69, 85, 12, 88, 72, 57], ⟨256, true, (30421/200000)⟩⟩, ⟨.polynomial 22, [0, 6, 78, 73, 32, 70, 53], ⟨569, true, (162739/1000000)⟩⟩, ⟨.polynomial 63, [67, 20, 33, 76, 12, 73, 52], ⟨379, true, (75831/500000)⟩⟩, ⟨.polynomial 61, [75, 83, 12, 77, 15, 69, 56], ⟨147, true, (32369/200000)⟩⟩, ⟨.polynomial 64, [21, 84, 35, 78, 15, 70, 57], ⟨479, true, (132767/1000000)⟩⟩, ⟨.polynomial 54, [75, 27, 19, 74, 45, 11, 63], ⟨168, true, (107633/1000000)⟩⟩]
def state42 : List Endpoint := [⟨168, true, (107633/1000000)⟩, ⟨479, true, (132767/1000000)⟩, ⟨147, true, (32369/200000)⟩, ⟨379, true, (75831/500000)⟩, ⟨569, true, (162739/1000000)⟩, ⟨256, true, (30421/200000)⟩, ⟨146, true, (86343/500000)⟩, ⟨257, true, (208673/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [92, 65, 91, 74, 9, 67, 29], ⟨78, true, (58453/500000)⟩⟩, ⟨.polynomial 56, [20, 66, 34, 75, 35, 70, 31], ⟨278, true, (50707/500000)⟩⟩, ⟨.polynomial 65, [11, 30, 77], ⟨13, true, (4933/12500)⟩⟩, ⟨.polynomial 28, [11, 31, 9], ⟨14, true, (113317/250000)⟩⟩, ⟨.polynomial 66, [12, 93, 40], ⟨49, true, (220203/500000)⟩⟩, ⟨.polynomial 57, [96, 33, 17], ⟨15, true, (384419/1000000)⟩⟩, ⟨.polynomial 29, [97, 95, 10], ⟨59, true, (348739/1000000)⟩⟩, ⟨.polynomial 34, [12, 92, 19], ⟨125, true, (40489/100000)⟩⟩]
def state43 : List Endpoint := [⟨125, true, (40489/100000)⟩, ⟨59, true, (348739/1000000)⟩, ⟨15, true, (384419/1000000)⟩, ⟨49, true, (220203/500000)⟩, ⟨14, true, (113317/250000)⟩, ⟨13, true, (4933/12500)⟩, ⟨278, true, (50707/500000)⟩, ⟨78, true, (58453/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [13, 91, 12], ⟨259, true, (101961/250000)⟩⟩, ⟨.polynomial 36, [16, 7, 76], ⟨258, true, (403087/1000000)⟩⟩, ⟨.polynomial 58, [95, 42, 10], ⟨128, true, (199109/500000)⟩⟩, ⟨.polynomial 38, [91, 14, 12], ⟨349, true, (377429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 87, 40, 21, 7, 0, 82], ⟨469, true, (99341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [76, 88, 41, 22, 7, 91], ⟨156, true, (159811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [76, 20, 42, 22, 112, 33, 32], ⟨236, true, (2974/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 1, 43, 106, 112, 29, 102], ⟨246, true, (117971/500000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (117971/500000)⟩, ⟨236, true, (2974/15625)⟩, ⟨156, true, (159811/1000000)⟩, ⟨469, true, (99341/500000)⟩, ⟨349, true, (377429/1000000)⟩, ⟨128, true, (199109/500000)⟩, ⟨258, true, (403087/1000000)⟩, ⟨259, true, (101961/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [77, 2, 44, 107, 58, 23, 42], ⟨267, true, (91279/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [78, 3, 45, 108, 110, 7, 6], ⟨268, true, (39571/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [79, 4, 46, 109, 59, 100, 99], ⟨346, true, (336751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [79, 99, 105, 43, 115, 111, 32], ⟨57, true, (381/1600)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [77, 30, 103, 5, 80, 68], ⟨346, false, (692791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [74, 8, 104, 5, 75, 68], ⟨468, false, (122903/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [74, 8, 107, 27, 108, 94, 24], ⟨467, true, (13209/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [74, 23, 5, 108, 82, 67, 99], ⟨356, false, (63057/100000)⟩⟩]
def state45 : List Endpoint := [⟨356, false, (63057/100000)⟩, ⟨467, true, (13209/125000)⟩, ⟨468, false, (122903/200000)⟩, ⟨346, false, (692791/1000000)⟩, ⟨57, true, (381/1600)⟩, ⟨346, true, (336751/1000000)⟩, ⟨268, true, (39571/200000)⟩, ⟨267, true, (91279/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨356, false, (63057/100000)⟩, ⟨467, true, (13209/125000)⟩, ⟨468, false, (122903/200000)⟩, ⟨346, false, (692791/1000000)⟩, ⟨57, true, (381/1600)⟩, ⟨346, true, (336751/1000000)⟩, ⟨268, true, (39571/200000)⟩, ⟨267, true, (91279/500000)⟩, ⟨246, true, (117971/500000)⟩, ⟨236, true, (2974/15625)⟩, ⟨156, true, (159811/1000000)⟩, ⟨469, true, (99341/500000)⟩, ⟨259, true, (101961/250000)⟩, ⟨125, true, (40489/100000)⟩, ⟨59, true, (348739/1000000)⟩, ⟨15, true, (384419/1000000)⟩, ⟨14, true, (113317/250000)⟩, ⟨13, true, (4933/12500)⟩, ⟨78, true, (58453/500000)⟩, ⟨569, true, (162739/1000000)⟩, ⟨256, true, (30421/200000)⟩, ⟨46, true, (37237/250000)⟩, ⟨369, true, (142509/1000000)⟩, ⟨123, true, (376101/1000000)⟩, ⟨234, true, (16473/50000)⟩, ⟨679, true, (78767/500000)⟩, ⟨17, true, (19981/50000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 23, 28, 29, 32, 34, 42, 43, 49, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [29, 25, 69, 7, 81, 26, 76], ⟨16, true, (65883/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [37, 59, 64, 67, 18, 17, 16], ⟨17, true, (400053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [38, 60, 65, 68, 25, 75, 15], ⟨127, true, (415893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [39, 61, 66, 69, 25, 14, 22], ⟨679, true, (9851/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 55, 59, 5, 28, 13, 78], ⟨237, true, (35879/250000)⟩⟩, ⟨.polynomial 62, [17, 48], ⟨359, true, (241807/1000000)⟩⟩, ⟨.polynomial 0, [83, 5, 16], ⟨15, true, (384577/1000000)⟩⟩, ⟨.polynomial 0, [54, 84, 6], ⟨156, false, (54403/125000)⟩⟩]
def state46 : List Endpoint := [⟨156, false, (54403/125000)⟩, ⟨15, true, (384577/1000000)⟩, ⟨359, true, (241807/1000000)⟩, ⟨237, true, (35879/250000)⟩, ⟨679, true, (9851/62500)⟩, ⟨127, true, (415893/1000000)⟩, ⟨17, true, (400053/1000000)⟩, ⟨16, true, (65883/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [12, 26, 61], ⟨58, true, (448031/1000000)⟩⟩, ⟨.polynomial 44, [4, 81, 75], ⟨234, true, (82379/250000)⟩⟩, ⟨.polynomial 45, [19, 81, 71], ⟨123, true, (23521/62500)⟩⟩, ⟨.polynomial 46, [20, 80, 33], ⟨239, true, (85169/200000)⟩⟩, ⟨.polynomial 47, [20, 81, 23], ⟨249, true, (65953/125000)⟩⟩, ⟨.polynomial 59, [33, 84, 23], ⟨125, true, (101229/250000)⟩⟩, ⟨.polynomial 6, [4, 73, 87, 82, 49], ⟨245, true, (55261/250000)⟩⟩, ⟨.polynomial 50, [93, 74, 8, 83, 45], ⟨45, true, (59887/250000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (59887/250000)⟩, ⟨245, true, (55261/250000)⟩, ⟨125, true, (101229/250000)⟩, ⟨249, true, (65953/125000)⟩, ⟨239, true, (85169/200000)⟩, ⟨123, true, (23521/62500)⟩, ⟨234, true, (82379/250000)⟩, ⟨58, true, (448031/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [9, 77, 15, 80, 65], ⟨156, true, (159939/1000000)⟩⟩, ⟨.polynomial 11, [81, 69, 78, 71, 9], ⟨139, true, (66527/500000)⟩⟩, ⟨.polynomial 14, [79, 32, 70, 96, 0, 95, 65], ⟨369, true, (71263/500000)⟩⟩, ⟨.polynomial 60, [9, 18, 86, 99, 8, 40, 60], ⟨36, true, (170157/1000000)⟩⟩, ⟨.polynomial 16, [88, 19, 79, 0, 87, 97, 50], ⟨46, true, (5961/40000)⟩⟩, ⟨.polynomial 17, [89, 18, 80, 16, 85, 93, 56], ⟨257, true, (208807/1000000)⟩⟩, ⟨.polynomial 53, [89, 91, 83, 9, 27, 92, 65], ⟨146, true, (172719/1000000)⟩⟩, ⟨.polynomial 20, [105, 84, 100, 12, 103, 87, 72], ⟨256, true, (76069/500000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (76069/500000)⟩, ⟨146, true, (172719/1000000)⟩, ⟨257, true, (208807/1000000)⟩, ⟨46, true, (5961/40000)⟩, ⟨36, true, (170157/1000000)⟩, ⟨369, true, (71263/500000)⟩, ⟨139, true, (66527/500000)⟩, ⟨156, true, (159939/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 22, [0, 6, 93, 88, 36, 85, 68], ⟨569, true, (162777/1000000)⟩⟩, ⟨.polynomial 63, [82, 20, 37, 91, 12, 88, 67], ⟨379, true, (6069/40000)⟩⟩, ⟨.polynomial 61, [90, 98, 12, 92, 15, 84, 71], ⟨147, true, (161909/1000000)⟩⟩, ⟨.polynomial 64, [21, 99, 39, 93, 15, 85, 72], ⟨479, true, (4151/31250)⟩⟩, ⟨.polynomial 54, [90, 27, 19, 89, 60, 11, 78], ⟨168, true, (53853/500000)⟩⟩, ⟨.polynomial 55, [107, 80, 106, 89, 9, 82, 29], ⟨78, true, (11693/100000)⟩⟩, ⟨.polynomial 56, [20, 81, 38, 90, 39, 85, 33], ⟨278, true, (101457/1000000)⟩⟩, ⟨.polynomial 65, [11, 30, 92], ⟨13, true, (394923/1000000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (394923/1000000)⟩, ⟨278, true, (101457/1000000)⟩, ⟨78, true, (11693/100000)⟩, ⟨168, true, (53853/500000)⟩, ⟨479, true, (4151/31250)⟩, ⟨147, true, (161909/1000000)⟩, ⟨379, true, (6069/40000)⟩, ⟨569, true, (162777/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (394923/1000000)⟩, ⟨278, true, (101457/1000000)⟩, ⟨78, true, (11693/100000)⟩, ⟨168, true, (53853/500000)⟩, ⟨479, true, (4151/31250)⟩, ⟨147, true, (161909/1000000)⟩, ⟨379, true, (6069/40000)⟩, ⟨569, true, (162777/1000000)⟩, ⟨256, true, (76069/500000)⟩, ⟨146, true, (172719/1000000)⟩, ⟨257, true, (208807/1000000)⟩, ⟨46, true, (5961/40000)⟩, ⟨36, true, (170157/1000000)⟩, ⟨369, true, (71263/500000)⟩, ⟨156, true, (159939/1000000)⟩, ⟨45, true, (59887/250000)⟩, ⟨245, true, (55261/250000)⟩, ⟨123, true, (23521/62500)⟩, ⟨234, true, (82379/250000)⟩, ⟨237, true, (35879/250000)⟩, ⟨679, true, (9851/62500)⟩, ⟨127, true, (415893/1000000)⟩, ⟨17, true, (400053/1000000)⟩, ⟨16, true, (65883/500000)⟩, ⟨268, true, (39571/200000)⟩, ⟨469, true, (99341/500000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 27, 28, 29, 30, 31, 38, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 28, [11, 23, 9], ⟨14, true, (45351/100000)⟩⟩, ⟨.polynomial 66, [12, 75, 26], ⟨49, true, (440707/1000000)⟩⟩, ⟨.polynomial 57, [78, 25, 16], ⟨15, true, (76941/200000)⟩⟩, ⟨.polynomial 29, [79, 77, 10], ⟨59, true, (348777/1000000)⟩⟩, ⟨.polynomial 34, [12, 74, 18], ⟨125, true, (405077/1000000)⟩⟩, ⟨.polynomial 35, [13, 73, 12], ⟨259, true, (81583/200000)⟩⟩, ⟨.polynomial 36, [16, 7, 58], ⟨258, true, (6301/15625)⟩⟩, ⟨.polynomial 58, [77, 31, 10], ⟨128, true, (398561/1000000)⟩⟩]
def state50 : List Endpoint := [⟨128, true, (398561/1000000)⟩, ⟨258, true, (6301/15625)⟩, ⟨259, true, (81583/200000)⟩, ⟨125, true, (405077/1000000)⟩, ⟨59, true, (348777/1000000)⟩, ⟨15, true, (76941/200000)⟩, ⟨49, true, (440707/1000000)⟩, ⟨14, true, (45351/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 38, [73, 14, 12], ⟨349, true, (377557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 69, 32, 21, 7, 0, 64], ⟨469, true, (198807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [58, 70, 33, 22, 7, 73], ⟨156, true, (159957/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [58, 20, 34, 22, 94, 29, 28], ⟨236, true, (190463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 1, 35, 88, 94, 28, 84], ⟨246, true, (235953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 2, 36, 89, 40, 23, 34], ⟨267, true, (182657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [60, 3, 37, 90, 92, 7, 6], ⟨268, true, (99/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [61, 4, 38, 91, 41, 82, 81], ⟨346, true, (336771/1000000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (336771/1000000)⟩, ⟨268, true, (99/500)⟩, ⟨267, true, (182657/1000000)⟩, ⟨246, true, (235953/1000000)⟩, ⟨236, true, (190463/1000000)⟩, ⟨156, true, (159957/1000000)⟩, ⟨469, true, (198807/1000000)⟩, ⟨349, true, (377557/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 81, 87, 35, 97, 93, 31], ⟨57, true, (238159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [59, 30, 85, 5, 62, 50], ⟨346, false, (692787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [56, 8, 86, 5, 57, 50], ⟨468, false, (61451/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [56, 8, 89, 27, 90, 76, 24], ⟨467, true, (105687/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [48, 40, 88, 6, 100, 42, 95], ⟨16, true, (6591/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [56, 78, 83, 86, 21, 20, 18], ⟨17, true, (40033/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 79, 84, 87, 39, 94, 17], ⟨127, true, (52009/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 80, 85, 88, 36, 13, 30], ⟨679, true, (78829/500000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (78829/500000)⟩, ⟨127, true, (52009/125000)⟩, ⟨17, true, (40033/100000)⟩, ⟨16, true, (6591/50000)⟩, ⟨467, true, (105687/1000000)⟩, ⟨468, false, (61451/100000)⟩, ⟨346, false, (692787/1000000)⟩, ⟨57, true, (238159/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 74, 78, 4, 42, 12, 97], ⟨237, true, (17943/125000)⟩⟩, ⟨.polynomial 62, [19, 67], ⟨359, true, (241849/1000000)⟩⟩, ⟨.polynomial 0, [102, 5, 15], ⟨15, true, (384777/1000000)⟩⟩, ⟨.polynomial 0, [73, 103, 6], ⟨156, false, (43517/100000)⟩⟩, ⟨.polynomial 42, [11, 30, 80], ⟨58, true, (448089/1000000)⟩⟩, ⟨.polynomial 44, [4, 100, 94], ⟨234, true, (41193/125000)⟩⟩, ⟨.polynomial 45, [18, 100, 90], ⟨123, true, (376463/1000000)⟩⟩, ⟨.polynomial 46, [19, 99, 44], ⟨239, true, (425989/1000000)⟩⟩]
def state53 : List Endpoint := [⟨239, true, (425989/1000000)⟩, ⟨123, true, (376463/1000000)⟩, ⟨234, true, (41193/125000)⟩, ⟨58, true, (448089/1000000)⟩, ⟨156, false, (43517/100000)⟩, ⟨15, true, (384777/1000000)⟩, ⟨359, true, (241849/1000000)⟩, ⟨237, true, (17943/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨239, true, (425989/1000000)⟩, ⟨123, true, (376463/1000000)⟩, ⟨234, true, (41193/125000)⟩, ⟨58, true, (448089/1000000)⟩, ⟨156, false, (43517/100000)⟩, ⟨15, true, (384777/1000000)⟩, ⟨359, true, (241849/1000000)⟩, ⟨237, true, (17943/125000)⟩, ⟨679, true, (78829/500000)⟩, ⟨127, true, (52009/125000)⟩, ⟨17, true, (40033/100000)⟩, ⟨16, true, (6591/50000)⟩, ⟨346, false, (692787/1000000)⟩, ⟨346, true, (336771/1000000)⟩, ⟨268, true, (99/500)⟩, ⟨246, true, (235953/1000000)⟩, ⟨236, true, (190463/1000000)⟩, ⟨156, true, (159957/1000000)⟩, ⟨469, true, (198807/1000000)⟩, ⟨259, true, (81583/200000)⟩, ⟨59, true, (348777/1000000)⟩, ⟨256, true, (76069/500000)⟩, ⟨46, true, (5961/40000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 19, 20, 21, 22, 26, 28, 40, 43, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [15, 65, 18], ⟨249, true, (6597/12500)⟩⟩, ⟨.polynomial 59, [22, 68, 18], ⟨125, true, (81019/200000)⟩⟩, ⟨.polynomial 6, [4, 57, 71, 66, 33], ⟨245, true, (27631/125000)⟩⟩, ⟨.polynomial 51, [8, 60, 14, 63, 48], ⟨156, true, (16001/100000)⟩⟩, ⟨.polynomial 11, [64, 52, 61, 54, 8], ⟨139, true, (13307/100000)⟩⟩, ⟨.polynomial 14, [62, 25, 53, 79, 0, 78, 48], ⟨369, true, (71267/500000)⟩⟩, ⟨.polynomial 60, [8, 17, 69, 82, 7, 28, 43], ⟨36, true, (170237/1000000)⟩⟩, ⟨.polynomial 16, [71, 18, 62, 0, 70, 80, 33], ⟨46, true, (149059/1000000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (149059/1000000)⟩, ⟨36, true, (170237/1000000)⟩, ⟨369, true, (71267/500000)⟩, ⟨139, true, (13307/100000)⟩, ⟨156, true, (16001/100000)⟩, ⟨245, true, (27631/125000)⟩, ⟨125, true, (81019/200000)⟩, ⟨249, true, (6597/12500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 17, [72, 17, 63, 15, 68, 76, 39], ⟨257, true, (52217/250000)⟩⟩, ⟨.polynomial 53, [72, 74, 66, 8, 22, 75, 48], ⟨146, true, (86369/500000)⟩⟩, ⟨.polynomial 20, [88, 67, 83, 11, 86, 70, 55], ⟨256, true, (38039/250000)⟩⟩, ⟨.polynomial 22, [0, 6, 76, 71, 30, 68, 51], ⟨569, true, (81397/500000)⟩⟩, ⟨.polynomial 63, [65, 19, 31, 74, 11, 71, 50], ⟨379, true, (151759/1000000)⟩⟩, ⟨.polynomial 61, [73, 81, 11, 75, 14, 67, 54], ⟨147, true, (161947/1000000)⟩⟩, ⟨.polynomial 64, [20, 82, 33, 76, 14, 68, 55], ⟨479, true, (2076/15625)⟩⟩, ⟨.polynomial 54, [73, 26, 18, 72, 43, 11, 61], ⟨168, true, (107737/1000000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (107737/1000000)⟩, ⟨479, true, (2076/15625)⟩, ⟨147, true, (161947/1000000)⟩, ⟨379, true, (151759/1000000)⟩, ⟨569, true, (81397/500000)⟩, ⟨256, true, (38039/250000)⟩, ⟨146, true, (86369/500000)⟩, ⟨257, true, (52217/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [18, 63, 31, 72, 32, 67, 28], ⟨278, true, (2537/25000)⟩⟩, ⟨.polynomial 65, [10, 28, 74], ⟨13, true, (395057/1000000)⟩⟩, ⟨.polynomial 28, [10, 29, 8], ⟨14, true, (453617/1000000)⟩⟩, ⟨.polynomial 66, [11, 90, 37], ⟨49, true, (220433/500000)⟩⟩, ⟨.polynomial 57, [93, 31, 16], ⟨15, true, (38483/100000)⟩⟩, ⟨.polynomial 29, [94, 92, 9], ⟨59, true, (174397/500000)⟩⟩, ⟨.polynomial 34, [11, 89, 18], ⟨125, true, (202583/500000)⟩⟩, ⟨.polynomial 35, [12, 88, 11], ⟨259, true, (8159/20000)⟩⟩]
def state56 : List Endpoint := [⟨259, true, (8159/20000)⟩, ⟨125, true, (202583/500000)⟩, ⟨59, true, (174397/500000)⟩, ⟨15, true, (38483/100000)⟩, ⟨49, true, (220433/500000)⟩, ⟨14, true, (453617/1000000)⟩, ⟨13, true, (395057/1000000)⟩, ⟨278, true, (2537/25000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [15, 7, 73], ⟨258, true, (100837/250000)⟩⟩, ⟨.polynomial 58, [92, 39, 9], ⟨128, true, (398737/1000000)⟩⟩, ⟨.polynomial 38, [88, 13, 11], ⟨349, true, (377623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [72, 84, 38, 20, 7, 0, 79], ⟨469, true, (99433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [73, 85, 39, 21, 7, 88], ⟨156, true, (80009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 19, 40, 21, 109, 31, 30], ⟨236, true, (190523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 1, 41, 103, 109, 27, 99], ⟨246, true, (117979/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 2, 42, 104, 55, 22, 40], ⟨267, true, (182701/1000000)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (182701/1000000)⟩, ⟨246, true, (117979/500000)⟩, ⟨236, true, (190523/1000000)⟩, ⟨156, true, (80009/500000)⟩, ⟨469, true, (99433/500000)⟩, ⟨349, true, (377623/1000000)⟩, ⟨128, true, (398737/1000000)⟩, ⟨258, true, (100837/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨267, true, (182701/1000000)⟩, ⟨246, true, (117979/500000)⟩, ⟨236, true, (190523/1000000)⟩, ⟨156, true, (80009/500000)⟩, ⟨469, true, (99433/500000)⟩, ⟨128, true, (398737/1000000)⟩, ⟨258, true, (100837/250000)⟩, ⟨259, true, (8159/20000)⟩, ⟨125, true, (202583/500000)⟩, ⟨59, true, (174397/500000)⟩, ⟨15, true, (38483/100000)⟩, ⟨14, true, (453617/1000000)⟩, ⟨13, true, (395057/1000000)⟩, ⟨168, true, (107737/1000000)⟩, ⟨147, true, (161947/1000000)⟩, ⟨569, true, (81397/500000)⟩, ⟨256, true, (38039/250000)⟩, ⟨46, true, (149059/1000000)⟩, ⟨369, true, (71267/500000)⟩, ⟨123, true, (376463/1000000)⟩, ⟨234, true, (41193/125000)⟩, ⟨679, true, (78829/500000)⟩, ⟨17, true, (40033/100000)⟩, ⟨16, true, (6591/50000)⟩, ⟨34, true, (46133/125000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 24, 26, 33, 34, 40, 42, 43, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [43, 3, 23, 72, 74, 6, 5], ⟨268, true, (198067/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,4, false⟩, [44, 4, 24, 73, 25, 64, 63], ⟨346, true, (336779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,4, true⟩, [41, 20, 66, 4, 44, 32], ⟨346, false, (346393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [38, 7, 67, 4, 39, 32], ⟨468, false, (614507/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [38, 7, 70, 20, 71, 57, 18], ⟨467, true, (21139/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [38, 18, 4, 71, 46, 32, 62], ⟨356, false, (315281/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [32, 27, 70, 6, 82, 28, 77], ⟨16, true, (26371/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [39, 60, 65, 68, 19, 18, 17], ⟨17, true, (400453/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (400453/1000000)⟩, ⟨16, true, (26371/200000)⟩, ⟨356, false, (315281/500000)⟩, ⟨467, true, (21139/200000)⟩, ⟨468, false, (614507/1000000)⟩, ⟨346, false, (346393/500000)⟩, ⟨346, true, (336779/1000000)⟩, ⟨268, true, (198067/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [40, 61, 66, 69, 27, 76, 16], ⟨127, true, (416167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 62, 67, 70, 27, 13, 24], ⟨679, true, (78839/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 56, 60, 5, 30, 12, 79], ⟨237, true, (143557/1000000)⟩⟩, ⟨.polynomial 62, [18, 50], ⟨359, true, (24187/100000)⟩⟩, ⟨.polynomial 0, [84, 5, 15], ⟨15, true, (384873/1000000)⟩⟩, ⟨.polynomial 0, [56, 85, 6], ⟨156, false, (87027/200000)⟩⟩, ⟨.polynomial 44, [3, 81, 75], ⟨234, true, (329557/1000000)⟩⟩, ⟨.polynomial 45, [17, 81, 71], ⟨123, true, (376523/1000000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (376523/1000000)⟩, ⟨234, true, (329557/1000000)⟩, ⟨156, false, (87027/200000)⟩, ⟨15, true, (384873/1000000)⟩, ⟨359, true, (24187/100000)⟩, ⟨237, true, (143557/1000000)⟩, ⟨679, true, (78839/500000)⟩, ⟨127, true, (416167/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [18, 80, 34], ⟨239, true, (426057/1000000)⟩⟩, ⟨.polynomial 47, [18, 81, 21], ⟨249, true, (32989/62500)⟩⟩, ⟨.polynomial 59, [34, 84, 21], ⟨125, true, (202587/500000)⟩⟩, ⟨.polynomial 67, [14, 69, 65], ⟨468, true, (58339/200000)⟩⟩, ⟨.polynomial 6, [5, 74, 88, 83, 51], ⟨245, true, (4421/20000)⟩⟩, ⟨.polynomial 51, [8, 77, 14, 80, 66], ⟨156, true, (40013/250000)⟩⟩, ⟨.polynomial 11, [81, 69, 78, 71, 8], ⟨139, true, (133081/1000000)⟩⟩, ⟨.polynomial 14, [79, 32, 70, 96, 0, 95, 66], ⟨369, true, (71269/500000)⟩⟩]
def state60 : List Endpoint := [⟨369, true, (71269/500000)⟩, ⟨139, true, (133081/1000000)⟩, ⟨156, true, (40013/250000)⟩, ⟨245, true, (4421/20000)⟩, ⟨468, true, (58339/200000)⟩, ⟨125, true, (202587/500000)⟩, ⟨249, true, (32989/62500)⟩, ⟨239, true, (426057/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [9, 17, 86, 99, 8, 41, 61], ⟨36, true, (170277/1000000)⟩⟩, ⟨.polynomial 16, [88, 18, 79, 0, 87, 97, 52], ⟨46, true, (3727/25000)⟩⟩, ⟨.polynomial 17, [89, 17, 80, 15, 85, 93, 57], ⟨257, true, (2089/10000)⟩⟩, ⟨.polynomial 53, [89, 91, 83, 9, 25, 92, 66], ⟨146, true, (172747/1000000)⟩⟩, ⟨.polynomial 20, [105, 84, 100, 12, 103, 87, 73], ⟨256, true, (30433/200000)⟩⟩, ⟨.polynomial 22, [0, 6, 93, 88, 36, 85, 69], ⟨569, true, (40701/250000)⟩⟩, ⟨.polynomial 63, [82, 19, 37, 91, 12, 88, 68], ⟨379, true, (75887/500000)⟩⟩, ⟨.polynomial 61, [90, 98, 12, 92, 15, 84, 72], ⟨147, true, (40491/250000)⟩⟩]
def state61 : List Endpoint := [⟨147, true, (40491/250000)⟩, ⟨379, true, (75887/500000)⟩, ⟨569, true, (40701/250000)⟩, ⟨256, true, (30433/200000)⟩, ⟨146, true, (172747/1000000)⟩, ⟨257, true, (2089/10000)⟩, ⟨46, true, (3727/25000)⟩, ⟨36, true, (170277/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨147, true, (40491/250000)⟩, ⟨379, true, (75887/500000)⟩, ⟨569, true, (40701/250000)⟩, ⟨256, true, (30433/200000)⟩, ⟨146, true, (172747/1000000)⟩, ⟨257, true, (2089/10000)⟩, ⟨46, true, (3727/25000)⟩, ⟨36, true, (170277/1000000)⟩, ⟨369, true, (71269/500000)⟩, ⟨156, true, (40013/250000)⟩, ⟨245, true, (4421/20000)⟩, ⟨468, true, (58339/200000)⟩, ⟨239, true, (426057/1000000)⟩, ⟨123, true, (376523/1000000)⟩, ⟨234, true, (329557/1000000)⟩, ⟨359, true, (24187/100000)⟩, ⟨679, true, (78839/500000)⟩, ⟨127, true, (416167/1000000)⟩, ⟨17, true, (400453/1000000)⟩, ⟨16, true, (26371/200000)⟩, ⟨356, false, (315281/500000)⟩, ⟨346, false, (346393/500000)⟩, ⟨246, true, (117979/500000)⟩, ⟨236, true, (190523/1000000)⟩, ⟨469, true, (99433/500000)⟩, ⟨259, true, (8159/20000)⟩, ⟨27, true, (62451/500000)⟩, ⟨279, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨47, true, (49177/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 20, 22, 23, 24, 25, 26, 29, 33, 34, 36, 39, 57, 58, 59, 60, 61, 64, 66, 67, 68, 73, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [15, 55, 25, 51, 12, 44, 35], ⟨479, true, (132879/1000000)⟩⟩, ⟨.polynomial 55, [62, 40, 61, 46, 8, 41, 21], ⟨78, true, (116949/1000000)⟩⟩, ⟨.polynomial 56, [16, 41, 24, 47, 25, 44, 23], ⟨278, true, (10149/100000)⟩⟩, ⟨.polynomial 65, [10, 22, 49], ⟨13, true, (98783/250000)⟩⟩, ⟨.polynomial 28, [10, 23, 8], ⟨14, true, (226841/500000)⟩⟩, ⟨.polynomial 66, [11, 63, 29], ⟨49, true, (220473/500000)⟩⟩, ⟨.polynomial 68, [35, 4, 48], ⟨48, true, (308303/1000000)⟩⟩, ⟨.polynomial 57, [67, 26, 16], ⟨15, true, (384907/1000000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (384907/1000000)⟩, ⟨48, true, (308303/1000000)⟩, ⟨49, true, (220473/500000)⟩, ⟨14, true, (226841/500000)⟩, ⟨13, true, (98783/250000)⟩, ⟨278, true, (10149/100000)⟩, ⟨78, true, (116949/1000000)⟩, ⟨479, true, (132879/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 29, [68, 66, 10], ⟨59, true, (87201/250000)⟩⟩, ⟨.polynomial 32, [32, 62, 17], ⟨239, true, (426061/1000000)⟩⟩, ⟨.polynomial 69, [65, 7, 52], ⟨248, true, (28749/100000)⟩⟩, ⟨.polynomial 35, [14, 64, 13], ⟨259, true, (407969/1000000)⟩⟩, ⟨.polynomial 38, [63, 13, 11], ⟨349, true, (377653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 59, 32, 20, 7, 0, 56], ⟨469, true, (99449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [52, 60, 33, 21, 6, 63], ⟨156, true, (160057/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [52, 19, 34, 21, 79, 29, 28], ⟨236, true, (47639/250000)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (47639/250000)⟩, ⟨156, true, (160057/1000000)⟩, ⟨469, true, (99449/500000)⟩, ⟨349, true, (377653/1000000)⟩, ⟨259, true, (407969/1000000)⟩, ⟨248, true, (28749/100000)⟩, ⟨239, true, (426061/1000000)⟩, ⟨59, true, (87201/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [52, 1, 35, 76, 79, 26, 72], ⟨246, true, (235961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 2, 36, 77, 43, 22, 34], ⟨267, true, (7309/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [51, 4, 71, 1, 52, 48], ⟨468, false, (307253/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [51, 4, 73, 22, 74, 63, 19], ⟨467, true, (105699/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [47, 36, 73, 2, 82, 38, 79], ⟨16, true, (131871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [52, 65, 69, 72, 17, 16, 13], ⟨17, true, (400527/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 61, 64, 2, 36, 6, 79], ⟨237, true, (28713/200000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (28713/200000)⟩, ⟨17, true, (400527/1000000)⟩, ⟨16, true, (131871/1000000)⟩, ⟨467, true, (105699/1000000)⟩, ⟨468, false, (307253/500000)⟩, ⟨267, true, (7309/40000)⟩, ⟨246, true, (235961/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-98783/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-226841/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-87201/250000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-426061/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-376523/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-407969/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor8 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-58339/200000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-131871/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-28713/200000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-400527/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-116949/1000000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-308303/1000000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-28749/100000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2]),(-1,[4])]
def factor38 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor42 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (98783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((98783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (226841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((226841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (87201/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((87201/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (426061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((426061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (376523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((376523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (407969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((407969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨468, true, (58339/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((58339/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (131871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((131871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (28713/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((28713/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (400527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((400527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (116949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((116949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (308303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((308303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (28749/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((28749/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation41.terms (by simpa [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((4357/31250),(44977/200000)), ((128021/1000000),(137197/500000)), ((732281/1000000),(759309/1000000)), ((531831/1000000),(817793/1000000)), ((673091/1000000),(741829/1000000)), ((414791/500000),(848487/1000000)), ((217479/1000000),(14347/62500)), ((58687/125000),(482987/1000000)), ((72953/100000),(431399/500000)), ((165707/500000),(613299/1000000)), ((952091/1000000),1), ((139961/1000000),(444323/1000000)), ((128021/1000000),(4221/15625)), ((437323/500000),1)]

def box0 : Box := [((31/251),(422813/1000000)), ((31/251),(111729/250000)), ((274783/500000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((577187/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(546113/1000000)), ((31/251),(478541/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(85137/200000)⟩, ⟨0,5,true,(114863/200000)⟩, ⟨1,0,false,(422813/1000000)⟩, ⟨1,5,true,(577187/1000000)⟩, ⟨2,12,false,(478541/1000000)⟩, ⟨3,1,false,(225217/500000)⟩, ⟨3,2,true,(274783/500000)⟩, ⟨4,1,false,(111729/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(422813/1000000)), ((31/251),(111729/250000)), ((138271/250000),(220/251)), ((529671/1000000),(220/251)), ((265737/500000),(422003/500000)), ((577187/1000000),(870923/1000000)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((410141/500000),1), ((31/251),(546113/1000000)), ((31/251),(234263/500000)), ((732679/1000000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(138271/250000)⟩, ⟨5,4,true,(265737/500000)⟩, ⟨5,12,false,(234263/500000)⟩, ⟨6,10,true,(722163/1000000)⟩, ⟨7,10,true,(410141/500000)⟩, ⟨8,4,false,(108763/125000)⟩, ⟨9,4,false,(422003/500000)⟩, ⟨10,5,false,(870923/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(413959/1000000)), ((31/251),(111729/250000)), ((138271/250000),(220/251)), ((529671/1000000),(220/251)), ((265737/500000),(422003/500000)), ((58047/100000),(870923/1000000)), ((35287/200000),(6474/15625)), ((88279/250000),(117901/200000)), ((406833/1000000),(220/251)), ((9533/50000),(161721/250000)), ((410141/500000),1), ((31/251),(543697/1000000)), ((31/251),(234263/500000)), ((749247/1000000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(749247/1000000)⟩, ⟨11,11,false,(543697/1000000)⟩, ⟨12,6,true,(35287/200000)⟩, ⟨13,6,false,(6474/15625)⟩, ⟨13,7,false,(117901/200000)⟩, ⟨14,9,true,(9533/50000)⟩, ⟨15,0,false,(413959/1000000)⟩, ⟨15,5,true,(58047/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(341703/1000000)), ((31/251),(111729/250000)), ((138271/250000),(220/251)), ((529671/1000000),(220/251)), ((265737/500000),(422003/500000)), ((58047/100000),(870923/1000000)), ((43301/200000),(171311/500000)), ((416921/1000000),(117901/200000)), ((79013/125000),(220/251)), ((120227/500000),(161721/250000)), ((410141/500000),1), ((31/251),(543697/1000000)), ((31/251),(213/500)), ((749247/1000000),1)]
def cutGroup3 : List Cut := [⟨15,8,true,(535881/1000000)⟩, ⟨16,9,true,(120227/500000)⟩, ⟨17,0,false,(341703/1000000)⟩, ⟨17,6,false,(171311/500000)⟩, ⟨17,7,true,(416921/1000000)⟩, ⟨18,6,true,(43301/200000)⟩, ⟨18,12,false,(213/500)⟩, ⟨19,8,true,(79013/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123811/1000000),(341703/1000000)), ((31107/250000),(111729/250000)), ((138271/250000),(218893/250000)), ((530359/1000000),(422003/500000)), ((265737/500000),(422003/500000)), ((62913/100000),(870923/1000000)), ((43301/200000),(171311/500000)), ((416921/1000000),(117901/200000)), ((79013/125000),(220/251)), ((120227/500000),(161721/250000)), ((410141/500000),1), ((31/251),(543697/1000000)), ((31107/250000),(213/500)), ((749247/1000000),1)]
def cutGroup4 : List Cut := [⟨20,3,false,(870923/1000000)⟩, ⟨21,2,false,(218893/250000)⟩, ⟨22,12,true,(31107/250000)⟩, ⟨23,1,true,(31107/250000)⟩, ⟨24,5,true,(62913/100000)⟩, ⟨25,3,false,(422003/500000)⟩, ⟨26,3,true,(530359/1000000)⟩, ⟨27,0,true,(123811/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123811/1000000),(341703/1000000)), ((124479/1000000),(221623/500000)), ((111361/200000),(218893/250000)), ((530359/1000000),(422003/500000)), ((16639/31250),(422003/500000)), ((62913/100000),(870923/1000000)), ((43301/200000),(171311/500000)), ((416921/1000000),(117901/200000)), ((79013/125000),(220/251)), ((120227/500000),(161721/250000)), ((410141/500000),1), ((123819/1000000),(257821/500000)), ((124479/1000000),(213/500)), ((749247/1000000),1)]
def cutGroup5 : List Cut := [⟨28,1,true,(124479/1000000)⟩, ⟨29,11,false,(535703/1000000)⟩, ⟨30,12,true,(124479/1000000)⟩, ⟨31,11,true,(123819/1000000)⟩, ⟨4,1,false,(221623/500000)⟩, ⟨4,2,true,(111361/200000)⟩, ⟨32,11,false,(257821/500000)⟩, ⟨5,4,true,(16639/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123811/1000000),(341703/1000000)), ((124479/1000000),(221623/500000)), ((312361/500000),(870867/1000000)), ((530359/1000000),(422003/500000)), ((16639/31250),(817793/1000000)), ((174247/250000),(432931/500000)), ((43301/200000),(171311/500000)), ((416921/1000000),(117901/200000)), ((79013/125000),(220/251)), ((120227/500000),(161721/250000)), ((164649/200000),1), ((123819/1000000),(471707/1000000)), ((124479/1000000),(213/500)), ((399651/500000),1)]
def cutGroup6 : List Cut := [⟨6,2,false,(870867/1000000)⟩, ⟨7,10,true,(164649/200000)⟩, ⟨9,4,false,(817793/1000000)⟩, ⟨10,5,false,(432931/500000)⟩, ⟨10,13,true,(399651/500000)⟩, ⟨11,11,false,(471707/1000000)⟩, ⟨13,2,true,(312361/500000)⟩, ⟨13,5,true,(174247/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123811/1000000),(44977/200000)), ((124479/1000000),(221623/500000)), ((312361/500000),(870867/1000000)), ((530359/1000000),(422003/500000)), ((673091/1000000),(817793/1000000)), ((174247/250000),(432931/500000)), ((43301/200000),(71467/250000)), ((58687/125000),(135953/250000)), ((79013/125000),(870867/1000000)), ((61033/250000),(161721/250000)), ((164649/200000),1), ((123819/1000000),(471707/1000000)), ((124479/1000000),(213/500)), ((399651/500000),1)]
def cutGroup7 : List Cut := [⟨13,7,false,(135953/250000)⟩, ⟨33,8,false,(870867/1000000)⟩, ⟨16,9,true,(48153/200000)⟩, ⟨34,9,true,(61033/250000)⟩, ⟨17,0,false,(44977/200000)⟩, ⟨17,4,true,(673091/1000000)⟩, ⟨17,6,false,(71467/250000)⟩, ⟨17,7,true,(58687/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((623/5000),(44977/200000)), ((124479/1000000),(137197/500000)), ((673091/1000000),(870867/1000000)), ((530359/1000000),(422003/500000)), ((673091/1000000),(817793/1000000)), ((174247/250000),(432931/500000)), ((217479/1000000),(71467/250000)), ((58687/125000),(135953/250000)), ((72953/100000),(870867/1000000)), ((61033/250000),(613299/1000000)), ((417787/500000),1), ((123819/1000000),(471707/1000000)), ((124479/1000000),(4221/15625)), ((399651/500000),1)]
def cutGroup8 : List Cut := [⟨35,9,false,(613299/1000000)⟩, ⟨18,1,false,(137197/500000)⟩, ⟨18,6,true,(217479/1000000)⟩, ⟨18,12,false,(4221/15625)⟩, ⟨19,8,true,(72953/100000)⟩, ⟨36,10,true,(417787/500000)⟩, ⟨37,2,true,(673091/1000000)⟩, ⟨38,0,true,(623/5000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((623/5000),(44977/200000)), ((125461/1000000),(137197/500000)), ((673091/1000000),(99061/125000)), ((531831/1000000),(817793/1000000)), ((673091/1000000),(800899/1000000)), ((174247/250000),(432931/500000)), ((217479/1000000),(71467/250000)), ((58687/125000),(135953/250000)), ((72953/100000),(870867/1000000)), ((61033/250000),(613299/1000000)), ((417787/500000),1), ((623/5000),(471707/1000000)), ((125461/1000000),(4221/15625)), ((399651/500000),1)]
def cutGroup9 : List Cut := [⟨39,11,true,(623/5000)⟩, ⟨21,2,false,(870727/1000000)⟩, ⟨22,12,true,(125461/1000000)⟩, ⟨23,1,true,(125461/1000000)⟩, ⟨25,3,false,(817793/1000000)⟩, ⟨26,3,true,(531831/1000000)⟩, ⟨40,2,false,(99061/125000)⟩, ⟨40,4,false,(800899/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((4357/31250),(44977/200000)), ((128021/1000000),(137197/500000)), ((673091/1000000),(759309/1000000)), ((531831/1000000),(817793/1000000)), ((673091/1000000),(99061/125000)), ((174247/250000),(432931/500000)), ((217479/1000000),(71467/250000)), ((58687/125000),(135953/250000)), ((72953/100000),(870867/1000000)), ((61033/250000),(613299/1000000)), ((13628/15625),1), ((139961/1000000),(444323/1000000)), ((128021/1000000),(4221/15625)), ((399651/500000),1)]
def cutGroup10 : List Cut := [⟨40,10,true,(13628/15625)⟩, ⟨40,11,false,(444323/1000000)⟩, ⟨41,4,false,(99061/125000)⟩, ⟨27,0,true,(4357/31250)⟩, ⟨28,1,true,(128021/1000000)⟩, ⟨30,12,true,(128021/1000000)⟩, ⟨31,11,true,(139961/1000000)⟩, ⟨7,2,false,(759309/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((4357/31250),(44977/200000)), ((128021/1000000),(137197/500000)), ((732281/1000000),(759309/1000000)), ((531831/1000000),(817793/1000000)), ((673091/1000000),(741829/1000000)), ((414791/500000),(848487/1000000)), ((217479/1000000),(14347/62500)), ((58687/125000),(135953/250000)), ((72953/100000),(870867/1000000)), ((61033/250000),(613299/1000000)), ((952091/1000000),1), ((139961/1000000),(444323/1000000)), ((128021/1000000),(4221/15625)), ((437323/500000),1)]
def cutGroup11 : List Cut := [⟨7,10,true,(952091/1000000)⟩, ⟨8,4,false,(30527/40000)⟩, ⟨9,4,false,(741829/1000000)⟩, ⟨10,5,false,(848487/1000000)⟩, ⟨10,13,true,(437323/500000)⟩, ⟨13,2,true,(732281/1000000)⟩, ⟨13,5,true,(414791/500000)⟩, ⟨13,6,false,(14347/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨13,7,false,(482987/1000000)⟩, ⟨42,9,true,(165707/500000)⟩, ⟨33,8,false,(431399/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_false p hbox hs hstate64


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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpmp
