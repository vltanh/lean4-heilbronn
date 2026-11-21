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

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,3) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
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
    cap_seed hs (2,1,8) false (52649305253/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52649305253/63001000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (-1,[357, 568]), (1,[358, 567])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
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
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 8 2 3 5 6
def clause : Clause := [[(-1,[235, 678]), (1,[356, 278]), (-1,[256, 378]), (-1,[236, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 63, 69, 67, 19], ⟨25, true, (26147/125000)⟩⟩, ⟨.polynomial 1, [75, 40, 68, 57, 12], ⟨38, true, (99877/1000000)⟩⟩, ⟨.polynomial 2, [70, 42, 69, 45, 6], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 3, [61, 44, 60, 49, 6], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 4, [62, 44, 0, 47, 8], ⟨237, true, (53033/500000)⟩⟩, ⟨.polynomial 5, [51, 43, 49, 46, 8], ⟨356, true, (49551/250000)⟩⟩, ⟨.polynomial 6, [64, 42, 61, 52, 9], ⟨245, true, (106963/500000)⟩⟩, ⟨.polynomial 7, [62, 50, 61, 52, 19], ⟨147, true, (76277/500000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (76277/500000)⟩, ⟨245, true, (106963/500000)⟩, ⟨356, true, (49551/250000)⟩, ⟨237, true, (53033/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨25, true, (26147/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 42, 71, 54, 26], ⟨359, true, (9609/50000)⟩⟩, ⟨.polynomial 9, [3, 36, 49, 37, 10], ⟨567, true, (94359/1000000)⟩⟩, ⟨.polynomial 10, [65, 48, 62, 55, 20], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 11, [64, 49, 63, 52, 21], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 12, [69, 41, 61, 53, 19], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 13, [68, 42, 62, 49, 20], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 14, [71, 79, 52, 13, 66, 81, 30], ⟨236, true, (71713/500000)⟩⟩, ⟨.polynomial 15, [67, 79, 40, 14, 65, 80, 31], ⟨268, true, (108103/1000000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (108103/1000000)⟩, ⟨236, true, (71713/500000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨139, true, (210237/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨567, true, (94359/1000000)⟩, ⟨359, true, (9609/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 79, 40, 83, 3, 81, 32], ⟨369, true, (5743/40000)⟩⟩, ⟨.polynomial 17, [13, 79, 58, 88, 74, 82, 24], ⟨36, true, (119983/1000000)⟩⟩, ⟨.polynomial 18, [64, 80, 54, 0, 63, 83, 20], ⟨46, true, (103177/1000000)⟩⟩, ⟨.polynomial 19, [65, 70, 55, 14, 60, 73, 22], ⟨257, true, (31991/200000)⟩⟩, ⟨.polynomial 20, [19, 58, 85, 77, 91, 61, 40], ⟨256, true, (71713/500000)⟩⟩, ⟨.polynomial 21, [2, 8, 80, 66, 87, 59, 41], ⟨469, true, (73719/500000)⟩⟩, ⟨.polynomial 22, [87, 9, 81, 63, 85, 60, 42], ⟨569, true, (5743/40000)⟩⟩, ⟨.polynomial 23, [57, 20, 86, 66, 89, 63, 41], ⟨379, true, (102609/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (102609/1000000)⟩, ⟨569, true, (5743/40000)⟩, ⟨469, true, (73719/500000)⟩, ⟨256, true, (71713/500000)⟩, ⟨257, true, (31991/200000)⟩, ⟨46, true, (103177/1000000)⟩, ⟨36, true, (119983/1000000)⟩, ⟨369, true, (5743/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 59, 91, 78, 23, 67, 35], ⟨47, true, (102739/1000000)⟩⟩, ⟨.polynomial 25, [92, 48, 64, 85, 23, 15, 40], ⟨367, true, (19311/200000)⟩⟩, ⟨.polynomial 26, [72, 52, 62, 0, 67, 59, 29], ⟨567, true, (99409/1000000)⟩⟩, ⟨.polynomial 27, [24, 2, 70], ⟨34, true, (367433/1000000)⟩⟩, ⟨.polynomial 28, [10, 87, 11], ⟨39, true, (178279/500000)⟩⟩, ⟨.polynomial 29, [10, 88, 7], ⟨49, true, (68723/200000)⟩⟩, ⟨.polynomial 30, [95, 89, 7], ⟨59, true, (13183/40000)⟩⟩, ⟨.polynomial 31, [26, 85, 74], ⟨234, true, (146033/500000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (146033/500000)⟩, ⟨59, true, (13183/40000)⟩, ⟨49, true, (68723/200000)⟩, ⟨39, true, (178279/500000)⟩, ⟨34, true, (367433/1000000)⟩, ⟨567, true, (99409/1000000)⟩, ⟨367, true, (19311/200000)⟩, ⟨47, true, (102739/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 84, 70], ⟨123, true, (164713/500000)⟩⟩, ⟨.polynomial 33, [12, 85, 21], ⟨125, true, (360821/1000000)⟩⟩, ⟨.polynomial 34, [14, 81, 61], ⟨258, true, (69191/200000)⟩⟩, ⟨.polynomial 35, [87, 19, 60], ⟨128, true, (294103/1000000)⟩⟩, ⟨.polynomial 36, [79, 12, 67], ⟨349, true, (288609/1000000)⟩⟩, ⟨.polynomial 37, [10, 64, 60], ⟨568, true, (285409/1000000)⟩⟩, ⟨.polynomial 38, [84], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 87, 98, 110, 106, 35, 30], ⟨356, true, (33653/125000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (33653/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨568, true, (285409/1000000)⟩, ⟨349, true, (288609/1000000)⟩, ⟨128, true, (294103/1000000)⟩, ⟨258, true, (69191/200000)⟩, ⟨125, true, (360821/1000000)⟩, ⟨123, true, (164713/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (33653/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨568, true, (285409/1000000)⟩, ⟨349, true, (288609/1000000)⟩, ⟨128, true, (294103/1000000)⟩, ⟨258, true, (69191/200000)⟩, ⟨125, true, (360821/1000000)⟩, ⟨123, true, (164713/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨59, true, (13183/40000)⟩, ⟨49, true, (68723/200000)⟩, ⟨39, true, (178279/500000)⟩, ⟨34, true, (367433/1000000)⟩, ⟨47, true, (102739/1000000)⟩, ⟨569, true, (5743/40000)⟩, ⟨256, true, (71713/500000)⟩, ⟨46, true, (103177/1000000)⟩, ⟨36, true, (119983/1000000)⟩, ⟨369, true, (5743/40000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨245, true, (106963/500000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 21, 22, 23, 26, 28, 29, 32, 33, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 92, 94, 95, 96, 99, 101, 102, 105, 107, 109, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [40, 55, 72, 17, 10, 3, 19], ⟨469, true, (163373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 22, 73, 17, 81, 9, 8], ⟨236, true, (74991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [38, 22, 74, 75, 81, 25, 70], ⟨246, true, (29021/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [39, 23, 75, 76, 79, 8, 7], ⟨268, true, (156981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [39, 18, 74, 77, 78, 15], ⟨36, true, (124879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [37, 60, 71, 3, 28, 67, 58], ⟨456, true, (79079/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [37, 27, 72, 3, 36, 30], ⟨468, false, (656907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [37, 57, 70, 74, 22, 1, 9], ⟨567, true, (41377/250000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (41377/250000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨456, true, (79079/500000)⟩, ⟨36, true, (124879/1000000)⟩, ⟨268, true, (156981/1000000)⟩, ⟨246, true, (29021/125000)⟩, ⟨236, true, (74991/500000)⟩, ⟨469, true, (163373/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [35, 52, 72, 74, 16, 69, 11], ⟨346, true, (334901/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [36, 53, 73, 75, 76, 31, 58], ⟨467, true, (4163/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [36, 62, 67, 70, 22, 84], ⟨37, true, (177387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [37, 63, 68, 71, 18, 79, 17], ⟨127, true, (378963/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 55, 62, 2, 20, 10, 81], ⟨237, true, (129249/1000000)⟩⟩, ⟨.polynomial 39, [2, 26, 73], ⟨34, true, (186563/500000)⟩⟩, ⟨.polynomial 40, [9, 84, 32], ⟨39, true, (180727/500000)⟩⟩, ⟨.polynomial 41, [31, 85, 14], ⟨49, true, (7191/20000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (7191/20000)⟩, ⟨39, true, (180727/500000)⟩, ⟨34, true, (186563/500000)⟩, ⟨237, true, (129249/1000000)⟩, ⟨127, true, (378963/1000000)⟩, ⟨37, true, (177387/1000000)⟩, ⟨467, true, (4163/40000)⟩, ⟨346, true, (334901/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 42, [3, 83, 76], ⟨234, true, (315249/1000000)⟩⟩, ⟨.polynomial 43, [15, 83, 72], ⟨123, true, (167991/500000)⟩⟩, ⟨.polynomial 44, [84, 14, 63], ⟨128, true, (342981/1000000)⟩⟩, ⟨.polynomial 45, [11, 65, 62], ⟨568, true, (87877/250000)⟩⟩, ⟨.polynomial 0, [100, 29, 95, 94, 59], ⟨25, true, (214839/1000000)⟩⟩, ⟨.polynomial 2, [7, 78, 95, 81, 47], ⟨37, true, (178513/1000000)⟩⟩, ⟨.polynomial 3, [5, 80, 4, 84, 47], ⟨235, true, (148727/500000)⟩⟩, ⟨.polynomial 6, [6, 76, 91, 85, 48], ⟨245, true, (109517/500000)⟩⟩]
def state7 : List Endpoint := [⟨245, true, (109517/500000)⟩, ⟨235, true, (148727/500000)⟩, ⟨37, true, (178513/1000000)⟩, ⟨25, true, (214839/1000000)⟩, ⟨568, true, (87877/250000)⟩, ⟨128, true, (342981/1000000)⟩, ⟨123, true, (167991/500000)⟩, ⟨234, true, (315249/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨245, true, (109517/500000)⟩, ⟨235, true, (148727/500000)⟩, ⟨37, true, (178513/1000000)⟩, ⟨25, true, (214839/1000000)⟩, ⟨568, true, (87877/250000)⟩, ⟨128, true, (342981/1000000)⟩, ⟨123, true, (167991/500000)⟩, ⟨234, true, (315249/1000000)⟩, ⟨49, true, (7191/20000)⟩, ⟨39, true, (180727/500000)⟩, ⟨237, true, (129249/1000000)⟩, ⟨127, true, (378963/1000000)⟩, ⟨346, true, (334901/1000000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨356, true, (33653/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨59, true, (13183/40000)⟩, ⟨146, true, (76277/500000)⟩, ⟨147, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 24, 25, 33, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [66, 43, 16, 54, 31], ⟨359, true, (42703/200000)⟩⟩, ⟨.polynomial 12, [7, 41, 58, 51, 24], ⟨139, true, (4333/20000)⟩⟩, ⟨.polynomial 46, [7, 42, 59, 43, 25], ⟨189, true, (1587/12500)⟩⟩, ⟨.polynomial 47, [56, 43, 1, 48, 18], ⟨149, true, (53/500)⟩⟩, ⟨.polynomial 14, [10, 69, 51, 7, 62, 70, 33], ⟨236, true, (152253/1000000)⟩⟩, ⟨.polynomial 17, [6, 69, 55, 74, 11, 70, 28], ⟨36, true, (65451/500000)⟩⟩, ⟨.polynomial 18, [60, 70, 51, 0, 59, 71, 21], ⟨46, true, (127299/1000000)⟩⟩, ⟨.polynomial 48, [57, 69, 54, 23, 21, 70, 39], ⟨156, true, (126363/1000000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (126363/1000000)⟩, ⟨46, true, (127299/1000000)⟩, ⟨36, true, (65451/500000)⟩, ⟨236, true, (152253/1000000)⟩, ⟨149, true, (53/500)⟩, ⟨189, true, (1587/12500)⟩, ⟨139, true, (4333/20000)⟩, ⟨359, true, (42703/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [62, 19, 53, 18, 58, 67, 27], ⟨257, true, (195041/1000000)⟩⟩, ⟨.polynomial 49, [69, 8, 5, 10, 66, 63, 24], ⟨249, true, (314141/1000000)⟩⟩, ⟨.polynomial 50, [15, 9, 7, 11, 67, 58, 25], ⟨289, true, (26191/100000)⟩⟩, ⟨.polynomial 22, [76, 9, 73, 61, 27, 58, 44], ⟨569, true, (30321/200000)⟩⟩, ⟨.polynomial 51, [8, 7, 69, 24, 2, 59, 37], ⟨369, true, (39587/250000)⟩⟩, ⟨.polynomial 23, [56, 15, 29, 65, 21, 62, 44], ⟨379, true, (61003/500000)⟩⟩, ⟨.polynomial 24, [85, 58, 80, 73, 17, 66, 41], ⟨47, true, (103439/1000000)⟩⟩, ⟨.polynomial 52, [14, 0, 31, 67, 24, 59, 49], ⟨479, true, (98519/1000000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (98519/1000000)⟩, ⟨47, true, (103439/1000000)⟩, ⟨379, true, (61003/500000)⟩, ⟨369, true, (39587/250000)⟩, ⟨569, true, (30321/200000)⟩, ⟨289, true, (26191/100000)⟩, ⟨249, true, (314141/1000000)⟩, ⟨257, true, (195041/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [84, 4, 5, 81, 83, 20, 44], ⟨256, true, (31153/200000)⟩⟩, ⟨.polynomial 54, [71, 54, 62, 4, 70, 5, 32], ⟨469, true, (43853/250000)⟩⟩, ⟨.polynomial 27, [20, 3, 70], ⟨34, true, (46869/125000)⟩⟩, ⟨.polynomial 28, [13, 81, 6], ⟨39, true, (1529/4000)⟩⟩, ⟨.polynomial 29, [13, 82, 2], ⟨49, true, (395711/1000000)⟩⟩, ⟨.polynomial 30, [86, 83, 9], ⟨59, true, (67521/200000)⟩⟩, ⟨.polynomial 32, [17, 80, 69], ⟨123, true, (338253/1000000)⟩⟩, ⟨.polynomial 33, [6, 81, 15], ⟨125, true, (46891/125000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (46891/125000)⟩, ⟨123, true, (338253/1000000)⟩, ⟨59, true, (67521/200000)⟩, ⟨49, true, (395711/1000000)⟩, ⟨39, true, (1529/4000)⟩, ⟨34, true, (46869/125000)⟩, ⟨469, true, (43853/250000)⟩, ⟨256, true, (31153/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [15, 79, 63], ⟨258, true, (381041/1000000)⟩⟩, ⟨.polynomial 36, [77, 11, 9], ⟨349, true, (12541/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 82, 88, 95, 92, 27, 25], ⟨356, true, (36257/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 74, 91, 21, 6, 1, 23], ⟨469, true, (88033/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [58, 45, 92, 21, 99, 35, 5], ⟨236, true, (161911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [58, 21, 93, 94, 97, 4, 34], ⟨268, true, (168813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 77, 88, 1, 30, 84, 75], ⟨456, true, (158877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [57, 78, 89, 2, 7, 81], ⟨156, true, (15937/125000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (15937/125000)⟩, ⟨456, true, (158877/1000000)⟩, ⟨268, true, (168813/1000000)⟩, ⟨236, true, (161911/1000000)⟩, ⟨469, true, (88033/500000)⟩, ⟨356, true, (36257/125000)⟩, ⟨349, true, (12541/40000)⟩, ⟨258, true, (381041/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [56, 74, 87, 91, 15, 1, 36], ⟨567, true, (36757/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 70, 89, 91, 40, 86, 7], ⟨346, true, (354861/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [55, 71, 90, 92, 93, 52, 18], ⟨467, true, (105101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [55, 79, 84, 87, 16, 101], ⟨37, true, (89437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [56, 80, 85, 88, 13, 96, 12], ⟨127, true, (48391/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [50, 73, 79, 2, 44, 8, 98], ⟨237, true, (6711/50000)⟩⟩, ⟨.polynomial 39, [2, 23, 90], ⟨34, true, (375313/1000000)⟩⟩, ⟨.polynomial 41, [32, 101, 11], ⟨49, true, (79273/200000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (79273/200000)⟩, ⟨34, true, (375313/1000000)⟩, ⟨237, true, (6711/50000)⟩, ⟨127, true, (48391/125000)⟩, ⟨37, true, (89437/500000)⟩, ⟨467, true, (105101/1000000)⟩, ⟨346, true, (354861/1000000)⟩, ⟨567, true, (36757/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨49, true, (79273/200000)⟩, ⟨34, true, (375313/1000000)⟩, ⟨237, true, (6711/50000)⟩, ⟨127, true, (48391/125000)⟩, ⟨346, true, (354861/1000000)⟩, ⟨567, true, (36757/200000)⟩, ⟨156, true, (15937/125000)⟩, ⟨268, true, (168813/1000000)⟩, ⟨236, true, (161911/1000000)⟩, ⟨356, true, (36257/125000)⟩, ⟨258, true, (381041/1000000)⟩, ⟨59, true, (67521/200000)⟩, ⟨39, true, (1529/4000)⟩, ⟨256, true, (31153/200000)⟩, ⟨46, true, (127299/1000000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 18, 20, 23, 33, 53, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [2, 58, 51], ⟨234, true, (16011/50000)⟩⟩, ⟨.polynomial 43, [9, 58, 47], ⟨123, true, (347911/1000000)⟩⟩, ⟨.polynomial 55, [15, 59, 8], ⟨125, true, (376261/1000000)⟩⟩, ⟨.polynomial 44, [60, 10, 40], ⟨128, true, (354813/1000000)⟩⟩, ⟨.polynomial 45, [9, 42, 39], ⟨568, true, (73957/200000)⟩⟩, ⟨.polynomial 0, [75, 16, 71, 70, 36], ⟨25, true, (107869/500000)⟩⟩, ⟨.polynomial 2, [7, 54, 71, 57, 25], ⟨37, true, (89473/500000)⟩⟩, ⟨.polynomial 3, [6, 56, 5, 60, 25], ⟨235, true, (60851/200000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (60851/200000)⟩, ⟨37, true, (89473/500000)⟩, ⟨25, true, (107869/500000)⟩, ⟨568, true, (73957/200000)⟩, ⟨128, true, (354813/1000000)⟩, ⟨125, true, (376261/1000000)⟩, ⟨123, true, (347911/1000000)⟩, ⟨234, true, (16011/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [7, 52, 67, 61, 26], ⟨245, true, (109867/500000)⟩⟩, ⟨.polynomial 8, [74, 51, 20, 62, 39], ⟨359, true, (216903/1000000)⟩⟩, ⟨.polynomial 12, [8, 49, 66, 59, 32], ⟨139, true, (27249/125000)⟩⟩, ⟨.polynomial 46, [7, 50, 67, 51, 33], ⟨189, true, (32073/250000)⟩⟩, ⟨.polynomial 47, [64, 51, 1, 56, 28], ⟨149, true, (10623/100000)⟩⟩, ⟨.polynomial 56, [12, 76, 65, 81, 11, 27, 37], ⟨36, true, (141173/1000000)⟩⟩, ⟨.polynomial 18, [67, 77, 58, 0, 66, 78, 30], ⟨46, true, (129059/1000000)⟩⟩, ⟨.polynomial 48, [64, 76, 61, 26, 24, 77, 46], ⟨156, true, (25919/200000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (25919/200000)⟩, ⟨46, true, (129059/1000000)⟩, ⟨36, true, (141173/1000000)⟩, ⟨149, true, (10623/100000)⟩, ⟨189, true, (32073/250000)⟩, ⟨139, true, (27249/125000)⟩, ⟨359, true, (216903/1000000)⟩, ⟨245, true, (109867/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [69, 19, 60, 18, 65, 74, 34], ⟨257, true, (198341/1000000)⟩⟩, ⟨.polynomial 49, [76, 7, 4, 9, 73, 70, 33], ⟨249, true, (39727/125000)⟩⟩, ⟨.polynomial 50, [14, 8, 6, 10, 74, 65, 34], ⟨289, true, (268841/1000000)⟩⟩, ⟨.polynomial 22, [83, 8, 80, 68, 30, 65, 51], ⟨569, true, (76463/500000)⟩⟩, ⟨.polynomial 51, [7, 28, 76, 24, 2, 66, 44], ⟨369, true, (83151/500000)⟩⟩, ⟨.polynomial 23, [63, 14, 32, 72, 21, 69, 51], ⟨379, true, (128373/1000000)⟩⟩, ⟨.polynomial 24, [92, 65, 87, 80, 16, 73, 48], ⟨47, true, (2071/20000)⟩⟩, ⟨.polynomial 52, [13, 0, 34, 74, 35, 66, 56], ⟨479, true, (20401/200000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (20401/200000)⟩, ⟨47, true, (2071/20000)⟩, ⟨379, true, (128373/1000000)⟩, ⟨369, true, (83151/500000)⟩, ⟨569, true, (76463/500000)⟩, ⟨289, true, (268841/1000000)⟩, ⟨249, true, (39727/125000)⟩, ⟨257, true, (198341/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 57, [73, 82, 21, 75, 22, 67, 50], ⟨147, true, (154859/1000000)⟩⟩, ⟨.polynomial 53, [92, 5, 6, 89, 91, 20, 52], ⟨256, true, (162459/1000000)⟩⟩, ⟨.polynomial 58, [73, 83, 36, 72, 86, 10, 52], ⟨168, true, (48763/500000)⟩⟩, ⟨.polynomial 54, [80, 63, 71, 6, 79, 7, 43], ⟨469, true, (177753/1000000)⟩⟩, ⟨.polynomial 27, [21, 5, 79], ⟨34, true, (46937/125000)⟩⟩, ⟨.polynomial 28, [15, 90, 8], ⟨39, true, (16019/40000)⟩⟩, ⟨.polynomial 29, [15, 91, 2], ⟨49, true, (99953/250000)⟩⟩, ⟨.polynomial 30, [95, 92, 11], ⟨59, true, (169463/500000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (169463/500000)⟩, ⟨49, true, (99953/250000)⟩, ⟨39, true, (16019/40000)⟩, ⟨34, true, (46937/125000)⟩, ⟨469, true, (177753/1000000)⟩, ⟨168, true, (48763/500000)⟩, ⟨256, true, (162459/1000000)⟩, ⟨147, true, (154859/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [6, 89, 16], ⟨125, true, (192527/500000)⟩⟩, ⟨.polynomial 34, [16, 87, 71], ⟨258, true, (384341/1000000)⟩⟩, ⟨.polynomial 35, [91, 41, 7], ⟨128, true, (359339/1000000)⟩⟩, ⟨.polynomial 36, [86, 13, 11], ⟨349, true, (161689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 91, 97, 104, 101, 28, 26], ⟨356, true, (293449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 83, 100, 23, 6, 1, 24], ⟨469, true, (178197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [67, 55, 101, 23, 108, 37, 36], ⟨236, true, (82377/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [67, 23, 102, 103, 106, 5, 4], ⟨268, true, (171583/1000000)⟩⟩]
def state17 : List Endpoint := [⟨268, true, (171583/1000000)⟩, ⟨236, true, (82377/500000)⟩, ⟨469, true, (178197/1000000)⟩, ⟨356, true, (293449/1000000)⟩, ⟨349, true, (161689/500000)⟩, ⟨128, true, (359339/1000000)⟩, ⟨258, true, (384341/1000000)⟩, ⟨125, true, (192527/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨268, true, (171583/1000000)⟩, ⟨236, true, (82377/500000)⟩, ⟨469, true, (178197/1000000)⟩, ⟨356, true, (293449/1000000)⟩, ⟨349, true, (161689/500000)⟩, ⟨258, true, (384341/1000000)⟩, ⟨125, true, (192527/500000)⟩, ⟨59, true, (169463/500000)⟩, ⟨39, true, (16019/40000)⟩, ⟨34, true, (46937/125000)⟩, ⟨168, true, (48763/500000)⟩, ⟨256, true, (162459/1000000)⟩, ⟨147, true, (154859/1000000)⟩, ⟨479, true, (20401/200000)⟩, ⟨47, true, (2071/20000)⟩, ⟨46, true, (129059/1000000)⟩, ⟨245, true, (109867/500000)⟩, ⟨568, true, (73957/200000)⟩, ⟨123, true, (347911/1000000)⟩, ⟨234, true, (16011/50000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 25, 31, 35, 38, 39, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [30, 50, 61, 1, 16, 57, 48], ⟨456, true, (2484/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [29, 46, 59, 63, 12, 0, 18], ⟨567, true, (47293/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [28, 12, 2, 63, 33, 23, 53], ⟨356, false, (78947/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [28, 44, 62, 64, 22, 59, 7], ⟨346, true, (180289/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [29, 45, 63, 65, 66, 16, 17], ⟨467, true, (53089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [29, 52, 57, 60, 14, 74], ⟨37, true, (89491/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [30, 53, 58, 61, 24, 69, 12], ⟨127, true, (394929/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [27, 47, 52, 2, 26, 8, 71], ⟨237, true, (67663/500000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (67663/500000)⟩, ⟨127, true, (394929/1000000)⟩, ⟨37, true, (89491/500000)⟩, ⟨467, true, (53089/500000)⟩, ⟨346, true, (180289/500000)⟩, ⟨356, false, (78947/125000)⟩, ⟨567, true, (47293/250000)⟩, ⟨456, true, (2484/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [2, 22, 63], ⟨34, true, (93883/250000)⟩⟩, ⟨.polynomial 41, [24, 74, 11], ⟨49, true, (6254/15625)⟩⟩, ⟨.polynomial 42, [2, 72, 65], ⟨234, true, (160663/500000)⟩⟩, ⟨.polynomial 43, [12, 72, 61], ⟨123, true, (175377/500000)⟩⟩, ⟨.polynomial 44, [73, 12, 22], ⟨128, true, (362109/1000000)⟩⟩, ⟨.polynomial 45, [11, 55, 53], ⟨568, true, (93793/250000)⟩⟩, ⟨.polynomial 0, [88, 21, 84, 83, 50], ⟨25, true, (107943/500000)⟩⟩, ⟨.polynomial 2, [6, 67, 84, 70, 39], ⟨37, true, (178989/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (178989/1000000)⟩, ⟨25, true, (107943/500000)⟩, ⟨568, true, (93793/250000)⟩, ⟨128, true, (362109/1000000)⟩, ⟨123, true, (175377/500000)⟩, ⟨234, true, (160663/500000)⟩, ⟨49, true, (6254/15625)⟩, ⟨34, true, (93883/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 3, [5, 69, 4, 73, 39], ⟨235, true, (305829/1000000)⟩⟩, ⟨.polynomial 6, [6, 65, 80, 74, 40], ⟨245, true, (21989/100000)⟩⟩, ⟨.polynomial 8, [87, 64, 25, 75, 53], ⟨359, true, (10873/50000)⟩⟩, ⟨.polynomial 12, [7, 62, 79, 72, 46], ⟨139, true, (27289/125000)⟩⟩, ⟨.polynomial 46, [7, 63, 80, 64, 47], ⟨189, true, (129113/1000000)⟩⟩, ⟨.polynomial 47, [77, 64, 1, 69, 42], ⟨149, true, (21257/200000)⟩⟩, ⟨.polynomial 56, [11, 89, 78, 94, 10, 37, 51], ⟨36, true, (17801/125000)⟩⟩, ⟨.polynomial 18, [80, 90, 71, 0, 79, 91, 44], ⟨46, true, (12927/100000)⟩⟩]
def state20 : List Endpoint := [⟨46, true, (12927/100000)⟩, ⟨36, true, (17801/125000)⟩, ⟨149, true, (21257/200000)⟩, ⟨189, true, (129113/1000000)⟩, ⟨139, true, (27289/125000)⟩, ⟨359, true, (10873/50000)⟩, ⟨245, true, (21989/100000)⟩, ⟨235, true, (305829/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 48, [77, 89, 74, 31, 27, 90, 60], ⟨156, true, (130123/1000000)⟩⟩, ⟨.polynomial 19, [82, 18, 73, 17, 78, 87, 48], ⟨257, true, (10049/50000)⟩⟩, ⟨.polynomial 49, [89, 7, 4, 9, 86, 83, 47], ⟨249, true, (63699/200000)⟩⟩, ⟨.polynomial 50, [14, 8, 6, 10, 87, 78, 48], ⟨289, true, (33993/125000)⟩⟩, ⟨.polynomial 22, [96, 8, 93, 81, 35, 78, 65], ⟨569, true, (153157/1000000)⟩⟩, ⟨.polynomial 51, [7, 30, 89, 25, 2, 79, 58], ⟨369, true, (42137/250000)⟩⟩, ⟨.polynomial 23, [76, 14, 37, 85, 20, 82, 65], ⟨379, true, (16139/125000)⟩⟩, ⟨.polynomial 24, [105, 78, 100, 93, 16, 86, 62], ⟨47, true, (6473/62500)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (6473/62500)⟩, ⟨379, true, (16139/125000)⟩, ⟨369, true, (42137/250000)⟩, ⟨569, true, (153157/1000000)⟩, ⟨289, true, (33993/125000)⟩, ⟨249, true, (63699/200000)⟩, ⟨257, true, (10049/50000)⟩, ⟨156, true, (130123/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [13, 0, 39, 87, 40, 79, 70], ⟨479, true, (104149/1000000)⟩⟩, ⟨.polynomial 57, [86, 95, 39, 88, 21, 80, 64], ⟨147, true, (19537/125000)⟩⟩, ⟨.polynomial 53, [105, 5, 6, 102, 104, 20, 66], ⟨256, true, (164527/1000000)⟩⟩, ⟨.polynomial 58, [86, 96, 40, 85, 99, 10, 66], ⟨168, true, (97999/1000000)⟩⟩, ⟨.polynomial 54, [93, 77, 84, 6, 92, 7, 57], ⟨469, true, (178309/1000000)⟩⟩, ⟨.polynomial 59, [20, 77, 2, 86, 38, 79, 34], ⟨278, true, (1169/12500)⟩⟩, ⟨.polynomial 27, [22, 6, 93], ⟨34, true, (375557/1000000)⟩⟩, ⟨.polynomial 28, [16, 104, 9], ⟨39, true, (100989/250000)⟩⟩]
def state22 : List Endpoint := [⟨39, true, (100989/250000)⟩, ⟨34, true, (375557/1000000)⟩, ⟨278, true, (1169/12500)⟩, ⟨469, true, (178309/1000000)⟩, ⟨168, true, (97999/1000000)⟩, ⟨256, true, (164527/1000000)⟩, ⟨147, true, (19537/125000)⟩, ⟨479, true, (104149/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨39, true, (100989/250000)⟩, ⟨34, true, (375557/1000000)⟩, ⟨278, true, (1169/12500)⟩, ⟨469, true, (178309/1000000)⟩, ⟨168, true, (97999/1000000)⟩, ⟨256, true, (164527/1000000)⟩, ⟨147, true, (19537/125000)⟩, ⟨479, true, (104149/1000000)⟩, ⟨47, true, (6473/62500)⟩, ⟨379, true, (16139/125000)⟩, ⟨569, true, (153157/1000000)⟩, ⟨257, true, (10049/50000)⟩, ⟨156, true, (130123/1000000)⟩, ⟨46, true, (12927/100000)⟩, ⟨36, true, (17801/125000)⟩, ⟨149, true, (21257/200000)⟩, ⟨359, true, (10873/50000)⟩, ⟨245, true, (21989/100000)⟩, ⟨235, true, (305829/1000000)⟩, ⟨568, true, (93793/250000)⟩, ⟨123, true, (175377/500000)⟩, ⟨234, true, (160663/500000)⟩, ⟨268, true, (171583/1000000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 21, 22, 23, 26, 28, 29, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [13, 67, 3], ⟨49, true, (400579/1000000)⟩⟩, ⟨.polynomial 30, [71, 68, 11], ⟨59, true, (339157/1000000)⟩⟩, ⟨.polynomial 33, [7, 65, 14], ⟨125, true, (7753/20000)⟩⟩, ⟨.polynomial 34, [14, 5, 48], ⟨258, true, (31/80)⟩⟩, ⟨.polynomial 35, [67, 26, 8], ⟨128, true, (181291/500000)⟩⟩, ⟨.polynomial 36, [63, 14, 12], ⟨349, true, (326261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [48, 67, 73, 80, 77, 24, 22], ⟨356, true, (147047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 60, 76, 21, 6, 1, 22], ⟨469, true, (178751/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (178751/1000000)⟩, ⟨356, true, (147047/500000)⟩, ⟨349, true, (326261/1000000)⟩, ⟨128, true, (181291/500000)⟩, ⟨258, true, (31/80)⟩, ⟨125, true, (7753/20000)⟩, ⟨59, true, (339157/1000000)⟩, ⟨49, true, (400579/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [45, 33, 77, 21, 84, 29, 28], ⟨236, true, (3309/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [45, 21, 78, 79, 82, 5, 4], ⟨268, true, (34497/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 63, 73, 1, 27, 70, 61], ⟨456, true, (79499/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [42, 59, 13, 75, 16, 0, 30], ⟨567, true, (95119/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [41, 16, 2, 75, 46, 36, 66], ⟨356, false, (631541/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 57, 74, 76, 34, 72, 7], ⟨346, true, (361809/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [42, 58, 75, 77, 78, 20, 21], ⟨467, true, (26711/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [42, 65, 70, 73, 16, 86], ⟨37, true, (89497/500000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (89497/500000)⟩, ⟨467, true, (26711/250000)⟩, ⟨346, true, (361809/1000000)⟩, ⟨356, false, (631541/1000000)⟩, ⟨567, true, (95119/500000)⟩, ⟨456, true, (79499/500000)⟩, ⟨268, true, (34497/200000)⟩, ⟨236, true, (3309/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [43, 66, 71, 74, 36, 81, 13], ⟨127, true, (397161/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [40, 60, 65, 2, 38, 8, 83], ⟨237, true, (135581/1000000)⟩⟩, ⟨.polynomial 39, [2, 26, 76], ⟨34, true, (187781/500000)⟩⟩, ⟨.polynomial 41, [32, 86, 11], ⟨49, true, (401021/1000000)⟩⟩, ⟨.polynomial 42, [2, 84, 78], ⟨234, true, (321581/1000000)⟩⟩, ⟨.polynomial 43, [12, 84, 74], ⟨123, true, (7029/20000)⟩⟩, ⟨.polynomial 44, [85, 12, 26], ⟨128, true, (90871/250000)⟩⟩, ⟨.polynomial 45, [11, 68, 66], ⟨568, true, (188119/500000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (188119/500000)⟩, ⟨128, true, (90871/250000)⟩, ⟨123, true, (7029/20000)⟩, ⟨234, true, (321581/1000000)⟩, ⟨49, true, (401021/1000000)⟩, ⟨34, true, (187781/500000)⟩, ⟨237, true, (135581/1000000)⟩, ⟨127, true, (397161/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [100, 22, 96, 95, 63], ⟨25, true, (26989/125000)⟩⟩, ⟨.polynomial 2, [6, 80, 96, 83, 52], ⟨37, true, (35799/200000)⟩⟩, ⟨.polynomial 3, [5, 82, 4, 86, 52], ⟨235, true, (76551/250000)⟩⟩, ⟨.polynomial 6, [6, 78, 92, 87, 53], ⟨245, true, (109963/500000)⟩⟩, ⟨.polynomial 8, [99, 77, 26, 88, 66], ⟨359, true, (108779/500000)⟩⟩, ⟨.polynomial 12, [7, 75, 91, 85, 59], ⟨139, true, (21839/100000)⟩⟩, ⟨.polynomial 46, [7, 76, 92, 77, 60], ⟨189, true, (32317/250000)⟩⟩, ⟨.polynomial 47, [90, 77, 1, 82, 55], ⟨149, true, (53149/500000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (53149/500000)⟩, ⟨189, true, (32317/250000)⟩, ⟨139, true, (21839/100000)⟩, ⟨359, true, (108779/500000)⟩, ⟨245, true, (109963/500000)⟩, ⟨235, true, (76551/250000)⟩, ⟨37, true, (35799/200000)⟩, ⟨25, true, (26989/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [11, 101, 91, 106, 10, 45, 64], ⟨36, true, (71311/500000)⟩⟩, ⟨.polynomial 18, [93, 102, 84, 0, 92, 103, 57], ⟨46, true, (129307/1000000)⟩⟩, ⟨.polynomial 48, [90, 101, 87, 32, 27, 102, 73], ⟨156, true, (130221/1000000)⟩⟩, ⟨.polynomial 19, [95, 18, 86, 17, 91, 99, 61], ⟨257, true, (100863/500000)⟩⟩, ⟨.polynomial 49, [101, 7, 4, 9, 98, 96, 60], ⟨249, true, (31863/100000)⟩⟩, ⟨.polynomial 50, [14, 8, 6, 10, 99, 91, 61], ⟨289, true, (272541/1000000)⟩⟩, ⟨.polynomial 22, [108, 8, 105, 94, 36, 91, 78], ⟨569, true, (153201/1000000)⟩⟩, ⟨.polynomial 51, [7, 30, 101, 25, 2, 92, 71], ⟨369, true, (84521/500000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (84521/500000)⟩, ⟨569, true, (153201/1000000)⟩, ⟨289, true, (272541/1000000)⟩, ⟨249, true, (31863/100000)⟩, ⟨257, true, (100863/500000)⟩, ⟨156, true, (130221/1000000)⟩, ⟨46, true, (129307/1000000)⟩, ⟨36, true, (71311/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨369, true, (84521/500000)⟩, ⟨569, true, (153201/1000000)⟩, ⟨289, true, (272541/1000000)⟩, ⟨257, true, (100863/500000)⟩, ⟨156, true, (130221/1000000)⟩, ⟨46, true, (129307/1000000)⟩, ⟨36, true, (71311/500000)⟩, ⟨149, true, (53149/500000)⟩, ⟨359, true, (108779/500000)⟩, ⟨245, true, (109963/500000)⟩, ⟨235, true, (76551/250000)⟩, ⟨37, true, (35799/200000)⟩, ⟨25, true, (26989/125000)⟩, ⟨568, true, (188119/500000)⟩, ⟨123, true, (7029/20000)⟩, ⟨234, true, (321581/1000000)⟩, ⟨49, true, (401021/1000000)⟩, ⟨356, false, (631541/1000000)⟩, ⟨268, true, (34497/200000)⟩, ⟨236, true, (3309/20000)⟩, ⟨469, true, (178751/1000000)⟩, ⟨258, true, (31/80)⟩, ⟨125, true, (7753/20000)⟩, ⟨59, true, (339157/1000000)⟩, ⟨39, true, (100989/250000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 27, 30, 31, 32, 36, 37, 38, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [51, 11, 23, 60, 16, 57, 40], ⟨379, true, (129253/1000000)⟩⟩, ⟨.polynomial 24, [79, 53, 74, 67, 13, 61, 37], ⟨47, true, (103571/1000000)⟩⟩, ⟨.polynomial 52, [10, 0, 25, 62, 26, 54, 45], ⟨479, true, (20911/200000)⟩⟩, ⟨.polynomial 57, [61, 69, 25, 63, 17, 55, 39], ⟨147, true, (156703/1000000)⟩⟩, ⟨.polynomial 53, [79, 5, 6, 76, 78, 17, 41], ⟨256, true, (82467/500000)⟩⟩, ⟨.polynomial 58, [61, 70, 26, 60, 73, 9, 41], ⟨168, true, (98401/1000000)⟩⟩, ⟨.polynomial 59, [16, 51, 1, 60, 25, 53, 23], ⟨278, true, (93743/1000000)⟩⟩, ⟨.polynomial 27, [18, 5, 67], ⟨34, true, (187783/500000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (187783/500000)⟩, ⟨278, true, (93743/1000000)⟩, ⟨168, true, (98401/1000000)⟩, ⟨256, true, (82467/500000)⟩, ⟨147, true, (156703/1000000)⟩, ⟨479, true, (20911/200000)⟩, ⟨47, true, (103571/1000000)⟩, ⟨379, true, (129253/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [14, 77, 8], ⟨39, true, (50583/125000)⟩⟩, ⟨.polynomial 29, [14, 78, 29], ⟨49, true, (200529/500000)⟩⟩, ⟨.polynomial 30, [82, 79, 11], ⟨59, true, (339201/1000000)⟩⟩, ⟨.polynomial 33, [6, 76, 15], ⟨125, true, (77631/200000)⟩⟩, ⟨.polynomial 34, [15, 5, 59], ⟨258, true, (388469/1000000)⟩⟩, ⟨.polynomial 35, [78, 31, 7], ⟨128, true, (181943/500000)⟩⟩, ⟨.polynomial 36, [74, 13, 11], ⟨349, true, (40851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 78, 84, 91, 88, 25, 23], ⟨356, true, (147113/500000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (147113/500000)⟩, ⟨349, true, (40851/125000)⟩, ⟨128, true, (181943/500000)⟩, ⟨258, true, (388469/1000000)⟩, ⟨125, true, (77631/200000)⟩, ⟨59, true, (339201/1000000)⟩, ⟨49, true, (200529/500000)⟩, ⟨39, true, (50583/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [58, 71, 87, 22, 6, 1, 23], ⟨469, true, (35781/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [56, 44, 88, 22, 95, 32, 31], ⟨236, true, (165613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [56, 22, 89, 90, 93, 5, 4], ⟨268, true, (34561/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [54, 74, 84, 1, 28, 81, 72], ⟨456, true, (159003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [53, 70, 13, 86, 15, 0, 33], ⟨567, true, (190449/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [52, 15, 2, 86, 57, 47, 77], ⟨356, false, (631529/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 68, 85, 87, 37, 83, 7], ⟨346, true, (362071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [53, 69, 86, 88, 89, 19, 20], ⟨467, true, (21399/200000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (21399/200000)⟩, ⟨346, true, (362071/1000000)⟩, ⟨356, false, (631529/1000000)⟩, ⟨567, true, (190449/1000000)⟩, ⟨456, true, (159003/1000000)⟩, ⟨268, true, (34561/200000)⟩, ⟨236, true, (165613/1000000)⟩, ⟨469, true, (35781/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (21399/200000)⟩, ⟨346, true, (362071/1000000)⟩, ⟨356, false, (631529/1000000)⟩, ⟨567, true, (190449/1000000)⟩, ⟨268, true, (34561/200000)⟩, ⟨236, true, (165613/1000000)⟩, ⟨469, true, (35781/200000)⟩, ⟨356, true, (147113/500000)⟩, ⟨258, true, (388469/1000000)⟩, ⟨125, true, (77631/200000)⟩, ⟨59, true, (339201/1000000)⟩, ⟨39, true, (50583/125000)⟩, ⟨34, true, (187783/500000)⟩, ⟨168, true, (98401/1000000)⟩, ⟨46, true, (129307/1000000)⟩, ⟨123, true, (7029/20000)⟩, ⟨234, true, (321581/1000000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 15, 16, 18, 29, 38, 39, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [21, 44, 49, 52, 12, 65], ⟨37, true, (44749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [22, 45, 50, 53, 16, 60, 10], ⟨127, true, (198841/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [19, 39, 44, 2, 18, 7, 62], ⟨237, true, (3391/25000)⟩⟩, ⟨.polynomial 41, [17, 64, 9], ⟨49, true, (100303/250000)⟩⟩, ⟨.polynomial 42, [1, 62, 56], ⟨234, true, (8041/25000)⟩⟩, ⟨.polynomial 43, [10, 62, 52], ⟨123, true, (351613/1000000)⟩⟩, ⟨.polynomial 44, [63, 10, 19], ⟨128, true, (182103/500000)⟩⟩, ⟨.polynomial 45, [10, 46, 44], ⟨568, true, (376449/1000000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (376449/1000000)⟩, ⟨128, true, (182103/500000)⟩, ⟨123, true, (351613/1000000)⟩, ⟨234, true, (8041/25000)⟩, ⟨49, true, (100303/250000)⟩, ⟨237, true, (3391/25000)⟩, ⟨127, true, (198841/500000)⟩, ⟨37, true, (44749/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [78, 18, 74, 73, 41], ⟨25, true, (215917/1000000)⟩⟩, ⟨.polynomial 3, [4, 59, 3, 63, 29], ⟨235, true, (76573/250000)⟩⟩, ⟨.polynomial 6, [5, 55, 69, 64, 30], ⟨245, true, (109967/500000)⟩⟩, ⟨.polynomial 8, [76, 54, 21, 65, 43], ⟨359, true, (27197/125000)⟩⟩, ⟨.polynomial 12, [6, 52, 68, 62, 36], ⟨139, true, (218409/1000000)⟩⟩, ⟨.polynomial 46, [6, 53, 69, 54, 37], ⟨189, true, (129349/1000000)⟩⟩, ⟨.polynomial 47, [67, 54, 1, 59, 32], ⟨149, true, (53151/500000)⟩⟩, ⟨.polynomial 56, [10, 78, 68, 83, 9, 29, 41], ⟨36, true, (142667/1000000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (142667/1000000)⟩, ⟨149, true, (53151/500000)⟩, ⟨189, true, (129349/1000000)⟩, ⟨139, true, (218409/1000000)⟩, ⟨359, true, (27197/125000)⟩, ⟨245, true, (109967/500000)⟩, ⟨235, true, (76573/250000)⟩, ⟨25, true, (215917/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [70, 79, 61, 0, 69, 80, 34], ⟨46, true, (25863/200000)⟩⟩, ⟨.polynomial 48, [67, 78, 64, 27, 24, 79, 50], ⟨156, true, (130241/1000000)⟩⟩, ⟨.polynomial 19, [72, 16, 63, 15, 68, 76, 38], ⟨257, true, (201901/1000000)⟩⟩, ⟨.polynomial 49, [78, 7, 4, 9, 75, 73, 37], ⟨249, true, (159329/500000)⟩⟩, ⟨.polynomial 50, [13, 8, 6, 10, 76, 68, 38], ⟨289, true, (136409/500000)⟩⟩, ⟨.polynomial 22, [85, 8, 82, 71, 31, 68, 55], ⟨569, true, (15321/100000)⟩⟩, ⟨.polynomial 51, [7, 27, 78, 23, 2, 69, 48], ⟨369, true, (42287/250000)⟩⟩, ⟨.polynomial 23, [66, 22, 33, 75, 19, 72, 55], ⟨379, true, (64643/500000)⟩⟩]
def state33 : List Endpoint := [⟨379, true, (64643/500000)⟩, ⟨369, true, (42287/250000)⟩, ⟨569, true, (15321/100000)⟩, ⟨289, true, (136409/500000)⟩, ⟨249, true, (159329/500000)⟩, ⟨257, true, (201901/1000000)⟩, ⟨156, true, (130241/1000000)⟩, ⟨46, true, (25863/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [94, 68, 89, 82, 15, 76, 52], ⟨47, true, (25893/250000)⟩⟩, ⟨.polynomial 52, [13, 0, 35, 77, 36, 69, 60], ⟨479, true, (104637/1000000)⟩⟩, ⟨.polynomial 57, [76, 84, 35, 78, 20, 70, 54], ⟨147, true, (31357/200000)⟩⟩, ⟨.polynomial 53, [94, 5, 6, 91, 93, 19, 56], ⟨256, true, (20629/125000)⟩⟩, ⟨.polynomial 58, [76, 85, 36, 75, 88, 10, 56], ⟨168, true, (98523/1000000)⟩⟩, ⟨.polynomial 59, [19, 66, 1, 75, 34, 68, 31], ⟨278, true, (23449/250000)⟩⟩, ⟨.polynomial 28, [14, 91, 7], ⟨39, true, (80963/200000)⟩⟩, ⟨.polynomial 30, [95, 92, 9], ⟨59, true, (33921/100000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (33921/100000)⟩, ⟨39, true, (80963/200000)⟩, ⟨278, true, (23449/250000)⟩, ⟨168, true, (98523/1000000)⟩, ⟨256, true, (20629/125000)⟩, ⟨147, true, (31357/200000)⟩, ⟨479, true, (104637/1000000)⟩, ⟨47, true, (25893/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [4, 89, 14], ⟨125, true, (388273/1000000)⟩⟩, ⟨.polynomial 34, [14, 3, 72], ⟨258, true, (388697/1000000)⟩⟩, ⟨.polynomial 35, [91, 38, 5], ⟨128, true, (45541/125000)⟩⟩, ⟨.polynomial 36, [87, 11, 9], ⟨349, true, (326923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 91, 97, 104, 101, 26, 24], ⟨356, true, (147127/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [68, 56, 100, 20, 107, 32, 31], ⟨236, true, (165651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [68, 20, 101, 102, 105, 4, 3], ⟨268, true, (1729/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 86, 96, 1, 28, 93, 84], ⟨456, true, (39751/250000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (39751/250000)⟩, ⟨268, true, (1729/10000)⟩, ⟨236, true, (165651/1000000)⟩, ⟨356, true, (147127/500000)⟩, ⟨349, true, (326923/1000000)⟩, ⟨128, true, (45541/125000)⟩, ⟨258, true, (388697/1000000)⟩, ⟨125, true, (388273/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨456, true, (39751/250000)⟩, ⟨268, true, (1729/10000)⟩, ⟨236, true, (165651/1000000)⟩, ⟨356, true, (147127/500000)⟩, ⟨349, true, (326923/1000000)⟩, ⟨258, true, (388697/1000000)⟩, ⟨125, true, (388273/1000000)⟩, ⟨59, true, (33921/100000)⟩, ⟨39, true, (80963/200000)⟩, ⟨278, true, (23449/250000)⟩, ⟨168, true, (98523/1000000)⟩, ⟨256, true, (20629/125000)⟩, ⟨147, true, (31357/200000)⟩, ⟨479, true, (104637/1000000)⟩, ⟨47, true, (25893/250000)⟩, ⟨46, true, (25863/200000)⟩, ⟨149, true, (53151/500000)⟩, ⟨568, true, (376449/1000000)⟩, ⟨123, true, (351613/1000000)⟩, ⟨234, true, (8041/25000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨128, false, (52649305253/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 25, 32, 34, 35, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [28, 44, 9, 60, 11, 0, 17], ⟨567, true, (190493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [27, 11, 2, 60, 31, 22, 51], ⟨356, false, (25261/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [27, 42, 59, 61, 21, 57, 6], ⟨346, true, (362129/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [28, 43, 60, 62, 63, 15, 16], ⟨467, true, (53513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [28, 50, 55, 58, 22, 65, 10], ⟨127, true, (99451/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [25, 44, 49, 1, 24, 7, 67], ⟨237, true, (67827/500000)⟩⟩, ⟨.polynomial 42, [0, 66, 60], ⟨234, true, (160827/500000)⟩⟩, ⟨.polynomial 43, [9, 66, 56], ⟨123, true, (351651/1000000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (351651/1000000)⟩, ⟨234, true, (160827/500000)⟩, ⟨237, true, (67827/500000)⟩, ⟨127, true, (99451/250000)⟩, ⟨467, true, (53513/500000)⟩, ⟨346, true, (362129/1000000)⟩, ⟨356, false, (25261/40000)⟩, ⟨567, true, (190493/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [67, 9, 18], ⟨128, true, (364423/1000000)⟩⟩, ⟨.polynomial 45, [8, 50, 48], ⟨568, true, (376493/1000000)⟩⟩, ⟨.polynomial 3, [3, 62, 2, 66, 33], ⟨235, true, (38289/125000)⟩⟩, ⟨.polynomial 8, [78, 56, 18, 67, 45], ⟨359, true, (10879/50000)⟩⟩, ⟨.polynomial 12, [4, 54, 70, 64, 39], ⟨139, true, (218413/1000000)⟩⟩, ⟨.polynomial 46, [4, 55, 71, 56, 40], ⟨189, true, (64687/500000)⟩⟩, ⟨.polynomial 56, [7, 79, 69, 84, 6, 29, 43], ⟨36, true, (71339/500000)⟩⟩, ⟨.polynomial 18, [71, 80, 62, 0, 70, 81, 36], ⟨46, true, (32329/250000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (32329/250000)⟩, ⟨36, true, (71339/500000)⟩, ⟨189, true, (64687/500000)⟩, ⟨139, true, (218413/1000000)⟩, ⟨359, true, (10879/50000)⟩, ⟨235, true, (38289/125000)⟩, ⟨568, true, (376493/1000000)⟩, ⟨128, true, (364423/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [68, 79, 65, 23, 19, 80, 51], ⟨156, true, (26049/200000)⟩⟩, ⟨.polynomial 19, [73, 12, 64, 11, 69, 77, 40], ⟨257, true, (201941/1000000)⟩⟩, ⟨.polynomial 49, [79, 6, 34, 7, 76, 74, 39], ⟨249, true, (39833/125000)⟩⟩, ⟨.polynomial 50, [10, 7, 5, 8, 77, 69, 40], ⟨289, true, (2729/10000)⟩⟩, ⟨.polynomial 22, [86, 7, 83, 72, 27, 69, 56], ⟨569, true, (38303/250000)⟩⟩, ⟨.polynomial 51, [37, 23, 79, 18, 2, 70, 50], ⟨369, true, (42293/250000)⟩⟩, ⟨.polynomial 52, [10, 36, 29, 76, 30, 68, 59], ⟨479, true, (20931/200000)⟩⟩, ⟨.polynomial 57, [75, 83, 29, 77, 15, 69, 53], ⟨147, true, (31361/200000)⟩⟩]
def state38 : List Endpoint := [⟨147, true, (31361/200000)⟩, ⟨479, true, (20931/200000)⟩, ⟨369, true, (42293/250000)⟩, ⟨569, true, (38303/250000)⟩, ⟨289, true, (2729/10000)⟩, ⟨249, true, (39833/125000)⟩, ⟨257, true, (201941/1000000)⟩, ⟨156, true, (26049/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [93, 3, 4, 90, 92, 14, 55], ⟨256, true, (33011/200000)⟩⟩, ⟨.polynomial 58, [75, 84, 30, 74, 87, 8, 55], ⟨168, true, (12319/125000)⟩⟩, ⟨.polynomial 60, [93, 65, 92, 74, 11, 67, 24], ⟨78, true, (112707/1000000)⟩⟩, ⟨.polynomial 59, [16, 66, 2, 75, 29, 68, 25], ⟨278, true, (5863/62500)⟩⟩, ⟨.polynomial 28, [13, 91, 6], ⟨39, true, (8097/20000)⟩⟩, ⟨.polynomial 30, [95, 92, 8], ⟨59, true, (84803/250000)⟩⟩, ⟨.polynomial 33, [5, 89, 13], ⟨125, true, (3883/10000)⟩⟩, ⟨.polynomial 34, [13, 3, 72], ⟨258, true, (388749/1000000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (388749/1000000)⟩, ⟨125, true, (3883/10000)⟩, ⟨59, true, (84803/250000)⟩, ⟨39, true, (8097/20000)⟩, ⟨278, true, (5863/62500)⟩, ⟨78, true, (112707/1000000)⟩, ⟨168, true, (12319/125000)⟩, ⟨256, true, (33011/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨258, true, (388749/1000000)⟩, ⟨125, true, (3883/10000)⟩, ⟨59, true, (84803/250000)⟩, ⟨39, true, (8097/20000)⟩, ⟨278, true, (5863/62500)⟩, ⟨78, true, (112707/1000000)⟩, ⟨168, true, (12319/125000)⟩, ⟨256, true, (33011/200000)⟩, ⟨147, true, (31361/200000)⟩, ⟨479, true, (20931/200000)⟩, ⟨569, true, (38303/250000)⟩, ⟨156, true, (26049/200000)⟩, ⟨46, true, (32329/250000)⟩, ⟨359, true, (10879/50000)⟩, ⟨235, true, (38289/125000)⟩, ⟨568, true, (376493/1000000)⟩, ⟨123, true, (351651/1000000)⟩, ⟨234, true, (160827/500000)⟩, ⟨456, true, (39751/250000)⟩, ⟨268, true, (1729/10000)⟩, ⟨47, true, (25893/250000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (15191399459/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (65686824075427/251000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 20, 21, 22, 24, 25, 32, 33, 46, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [57, 19, 6], ⟨128, true, (91113/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [38, 56, 61, 68, 65, 15, 14], ⟨356, true, (294261/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [35, 25, 64, 14, 71, 19, 18], ⟨236, true, (8283/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [35, 14, 65, 66, 69, 3, 2], ⟨268, true, (6917/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [32, 47, 8, 62, 11, 22, 19], ⟨567, true, (190503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [31, 44, 60, 62, 63, 13, 14], ⟨467, true, (107033/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [27, 44, 49, 0, 23, 3, 65], ⟨237, true, (135657/1000000)⟩⟩, ⟨.polynomial 42, [0, 65, 59], ⟨234, true, (321657/1000000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (321657/1000000)⟩, ⟨237, true, (135657/1000000)⟩, ⟨467, true, (107033/1000000)⟩, ⟨567, true, (190503/1000000)⟩, ⟨268, true, (6917/40000)⟩, ⟨236, true, (8283/50000)⟩, ⟨356, true, (294261/1000000)⟩, ⟨128, true, (91113/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [5, 65, 55], ⟨123, true, (17583/50000)⟩⟩, ⟨.polynomial 44, [66, 5, 15], ⟨128, true, (364477/1000000)⟩⟩, ⟨.polynomial 45, [5, 50, 48], ⟨568, true, (376503/1000000)⟩⟩, ⟨.polynomial 3, [3, 61, 2, 65, 35], ⟨235, true, (306317/1000000)⟩⟩, ⟨.polynomial 8, [76, 56, 14, 66, 46], ⟨359, true, (217581/1000000)⟩⟩, ⟨.polynomial 46, [3, 54, 69, 55, 40], ⟨189, true, (6469/50000)⟩⟩, ⟨.polynomial 56, [6, 76, 67, 81, 5, 26, 43], ⟨36, true, (3567/25000)⟩⟩, ⟨.polynomial 18, [69, 77, 61, 0, 68, 78, 37], ⟨46, true, (129317/1000000)⟩⟩]
def state41 : List Endpoint := [⟨46, true, (129317/1000000)⟩, ⟨36, true, (3567/25000)⟩, ⟨189, true, (6469/50000)⟩, ⟨359, true, (217581/1000000)⟩, ⟨235, true, (306317/1000000)⟩, ⟨568, true, (376503/1000000)⟩, ⟨128, true, (364477/1000000)⟩, ⟨123, true, (17583/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨46, true, (129317/1000000)⟩, ⟨36, true, (3567/25000)⟩, ⟨189, true, (6469/50000)⟩, ⟨359, true, (217581/1000000)⟩, ⟨235, true, (306317/1000000)⟩, ⟨568, true, (376503/1000000)⟩, ⟨128, true, (364477/1000000)⟩, ⟨123, true, (17583/50000)⟩, ⟨234, true, (321657/1000000)⟩, ⟨356, true, (294261/1000000)⟩, ⟨125, true, (3883/10000)⟩, ⟨59, true, (84803/250000)⟩, ⟨39, true, (8097/20000)⟩, ⟨78, true, (112707/1000000)⟩, ⟨569, true, (38303/250000)⟩, ⟨47, true, (25893/250000)⟩, ⟨468, false, (656907/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (76277/500000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (125518499/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10464737193/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 17, 18, 19, 21, 26, 36, 37, 38, 39, 41, 42, 46, 47, 49, 51, 52, 54, 55, 57, 59, 61, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [34, 42, 31, 11, 9, 43, 24], ⟨156, true, (65123/500000)⟩⟩, ⟨.polynomial 50, [7, 4, 3, 5, 39, 33, 18], ⟨289, true, (6823/25000)⟩⟩, ⟨.polynomial 52, [5, 17, 13, 38, 14, 32, 27], ⟨479, true, (104659/1000000)⟩⟩, ⟨.polynomial 57, [37, 43, 13, 39, 10, 33, 24], ⟨147, true, (156809/1000000)⟩⟩, ⟨.polynomial 53, [51, 18, 2, 49, 50, 9, 26], ⟨256, true, (8253/50000)⟩⟩, ⟨.polynomial 61, [6, 49, 36], ⟨13, true, (8217/25000)⟩⟩, ⟨.polynomial 62, [6, 50, 24], ⟨14, true, (374871/1000000)⟩⟩, ⟨.polynomial 63, [52, 51, 6], ⟨15, true, (158123/500000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (158123/500000)⟩, ⟨14, true, (374871/1000000)⟩, ⟨13, true, (8217/25000)⟩, ⟨256, true, (8253/50000)⟩, ⟨147, true, (156809/1000000)⟩, ⟨479, true, (104659/1000000)⟩, ⟨289, true, (6823/25000)⟩, ⟨156, true, (65123/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 33, [3, 47, 7], ⟨125, true, (194153/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [32, 27, 53, 9, 58, 17, 16], ⟨236, true, (82831/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [30, 37, 47, 49, 50, 6, 7], ⟨467, true, (53517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [30, 41, 44, 47, 5, 4, 3], ⟨17, true, (41287/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [28, 38, 41, 1, 20, 2, 53], ⟨237, true, (67829/500000)⟩⟩, ⟨.polynomial 43, [3, 52, 44], ⟨123, true, (175831/500000)⟩⟩, ⟨.polynomial 57, [48, 54, 5, 50, 0, 44, 35], ⟨147, true, (15681/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [35, 42, 52, 54, 55, 0, 12], ⟨467, true, (21407/200000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (21407/200000)⟩, ⟨147, true, (15681/100000)⟩, ⟨123, true, (175831/500000)⟩, ⟨237, true, (67829/500000)⟩, ⟨17, true, (41287/125000)⟩, ⟨467, true, (53517/500000)⟩, ⟨236, true, (82831/500000)⟩, ⟨125, true, (194153/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨467, true, (21407/200000)⟩, ⟨237, true, (67829/500000)⟩, ⟨17, true, (41287/125000)⟩, ⟨59, true, (84803/250000)⟩, ⟨78, true, (112707/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 3, 4, 27, 29, 33, 42, 44, 45, 47, 48, 49, 51, 53, 54, 56, 57, 60, 61, 64, 65] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [0, 8, 6], ⟨468, true, (58607/200000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (58607/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-84803/250000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-58607/200000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-67829/500000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-41287/125000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-112707/1000000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (84803/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((84803/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (58607/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((58607/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (67829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((67829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (41287/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((41287/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (112707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((112707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((61977/500000),(227549/500000)), ((62199/500000),(115529/250000)), ((533003/1000000),(87453/100000)), ((66319/125000),(431833/500000)), ((533003/1000000),(431833/500000)), ((284969/500000),(871553/1000000)), ((3887/31250),(189833/500000)), ((357729/1000000),(320627/500000)), ((78187/125000),(54659/62500)), ((236577/1000000),(317513/500000)), ((101437/125000),1), ((61977/500000),(265279/500000)), ((34909/250000),(238997/500000)), ((746537/1000000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(54257/62500)), ((22613/40000),(10921/12500)), ((123971/1000000),(208637/500000)), ((88279/250000),(161721/250000)), ((406833/1000000),(220/251)), ((177223/1000000),(161721/250000)), ((808671/1000000),1), ((31/251),(67771/125000)), ((8243/62500),(122371/250000)), ((184623/250000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(122371/250000)⟩, ⟨1,12,true,(8243/62500)⟩, ⟨2,10,true,(808671/1000000)⟩, ⟨3,4,false,(54257/62500)⟩, ⟨4,5,false,(10921/12500)⟩, ⟨4,13,true,(184623/250000)⟩, ⟨5,11,false,(67771/125000)⟩, ⟨6,6,true,(123971/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(459719/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(54257/62500)), ((22613/40000),(10921/12500)), ((123971/1000000),(81883/200000)), ((355803/1000000),(644003/1000000)), ((110073/250000),(220/251)), ((234199/1000000),(161721/250000)), ((808671/1000000),1), ((31/251),(67771/125000)), ((8243/62500),(122371/250000)), ((184623/250000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(83159/200000)⟩, ⟨7,7,false,(644003/1000000)⟩, ⟨8,9,true,(180159/1000000)⟩, ⟨9,8,true,(110073/250000)⟩, ⟨10,9,true,(234199/1000000)⟩, ⟨11,0,false,(459719/1000000)⟩, ⟨11,6,false,(81883/200000)⟩, ⟨11,7,true,(355803/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(459719/1000000)), ((123971/1000000),(470329/1000000)), ((529671/1000000),(876029/1000000)), ((529671/1000000),(54257/62500)), ((529671/1000000),(54257/62500)), ((142003/250000),(10921/12500)), ((123971/1000000),(77933/200000)), ((355803/1000000),(644003/1000000)), ((622671/1000000),(220/251)), ((234199/1000000),(161721/250000)), ((808671/1000000),1), ((31/251),(67771/125000)), ((8243/62500),(122371/250000)), ((184623/250000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(463809/1000000)⟩, ⟨13,6,false,(77933/200000)⟩, ⟨14,8,true,(622671/1000000)⟩, ⟨15,3,false,(10921/12500)⟩, ⟨16,2,false,(876029/1000000)⟩, ⟨17,1,true,(123971/1000000)⟩, ⟨18,5,true,(142003/250000)⟩, ⟨19,3,false,(54257/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6183/50000),(459719/1000000)), ((30999/250000),(465149/1000000)), ((531443/1000000),(876029/1000000)), ((265009/500000),(54257/62500)), ((21251/40000),(54257/62500)), ((142003/250000),(10921/12500)), ((123971/1000000),(77933/200000)), ((355803/1000000),(644003/1000000)), ((622671/1000000),(220/251)), ((234199/1000000),(161721/250000)), ((808671/1000000),1), ((7729/62500),(67771/125000)), ((8243/62500),(240517/500000)), ((184623/250000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(531443/1000000)⟩, ⟨21,4,true,(21251/40000)⟩, ⟨22,1,false,(465149/1000000)⟩, ⟨22,3,true,(265009/500000)⟩, ⟨23,0,true,(6183/50000)⟩, ⟨24,1,true,(30999/250000)⟩, ⟨0,12,false,(240517/500000)⟩, ⟨25,11,true,(7729/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6183/50000),(459719/1000000)), ((30999/250000),(465149/1000000)), ((531443/1000000),(218769/250000)), ((265009/500000),(54257/62500)), ((21251/40000),(216291/250000)), ((142003/250000),(872207/1000000)), ((1553/12500),(77933/200000)), ((355803/1000000),(644003/1000000)), ((622671/1000000),(220/251)), ((234199/1000000),(161721/250000)), ((810351/1000000),1), ((7729/62500),(533609/1000000)), ((34357/250000),(240517/500000)), ((5953/8000),1)]
def cutGroup4 : List Cut := [⟨1,12,true,(34357/250000)⟩, ⟨26,2,false,(218769/250000)⟩, ⟨2,10,true,(810351/1000000)⟩, ⟨3,4,false,(216291/250000)⟩, ⟨4,5,false,(872207/1000000)⟩, ⟨4,13,true,(5953/8000)⟩, ⟨5,11,false,(533609/1000000)⟩, ⟨6,6,true,(1553/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6183/50000),(228283/500000)), ((30999/250000),(465149/1000000)), ((531443/1000000),(218769/250000)), ((265009/500000),(54257/62500)), ((21251/40000),(216291/250000)), ((142003/250000),(872207/1000000)), ((1553/12500),(382349/1000000)), ((178499/500000),(321049/500000)), ((124867/200000),(218769/250000)), ((117953/500000),(12763/20000)), ((810351/1000000),1), ((7729/62500),(533609/1000000)), ((34357/250000),(240517/500000)), ((5953/8000),1)]
def cutGroup5 : List Cut := [⟨7,7,false,(321049/500000)⟩, ⟨27,8,false,(218769/250000)⟩, ⟨10,9,true,(117953/500000)⟩, ⟨11,0,false,(228283/500000)⟩, ⟨11,7,true,(178499/500000)⟩, ⟨12,9,false,(12763/20000)⟩, ⟨13,6,false,(382349/1000000)⟩, ⟨14,8,true,(124867/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123821/1000000),(228283/500000)), ((124267/1000000),(465149/1000000)), ((532427/1000000),(875049/1000000)), ((265009/500000),(216291/250000)), ((33281/62500),(216291/250000)), ((569207/1000000),(872207/1000000)), ((1553/12500),(382349/1000000)), ((178499/500000),(321049/500000)), ((124867/200000),(218769/250000)), ((117953/500000),(12763/20000)), ((810351/1000000),1), ((123821/1000000),(533609/1000000)), ((34357/250000),(240517/500000)), ((5953/8000),1)]
def cutGroup6 : List Cut := [⟨28,0,true,(123821/1000000)⟩, ⟨29,11,true,(123821/1000000)⟩, ⟨16,2,false,(875049/1000000)⟩, ⟨17,1,true,(124267/1000000)⟩, ⟨18,5,true,(569207/1000000)⟩, ⟨19,3,false,(216291/250000)⟩, ⟨20,2,true,(532427/1000000)⟩, ⟨21,4,true,(33281/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12387/100000),(228283/500000)), ((124267/1000000),(463141/1000000)), ((33281/62500),(54659/62500)), ((26519/50000),(216291/250000)), ((33281/62500),(216291/250000)), ((569207/1000000),(872207/1000000)), ((1553/12500),(382349/1000000)), ((178499/500000),(321049/500000)), ((124867/200000),(218769/250000)), ((117953/500000),(12763/20000)), ((810351/1000000),1), ((12387/100000),(533609/1000000)), ((34909/250000),(238997/500000)), ((5953/8000),1)]
def cutGroup7 : List Cut := [⟨22,1,false,(463141/1000000)⟩, ⟨22,3,true,(26519/50000)⟩, ⟨30,2,true,(33281/62500)⟩, ⟨23,0,true,(12387/100000)⟩, ⟨0,12,false,(238997/500000)⟩, ⟨25,11,true,(12387/100000)⟩, ⟨1,12,true,(34909/250000)⟩, ⟨26,2,false,(54659/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12387/100000),(228283/500000)), ((124267/1000000),(463141/1000000)), ((33281/62500),(54659/62500)), ((26519/50000),(216291/250000)), ((33281/62500),(431833/500000)), ((569207/1000000),(871553/1000000)), ((3887/31250),(382349/1000000)), ((178499/500000),(320627/500000)), ((124867/200000),(54659/62500)), ((117953/500000),(12763/20000)), ((101437/125000),1), ((12387/100000),(265279/500000)), ((34909/250000),(238997/500000)), ((746537/1000000),1)]
def cutGroup8 : List Cut := [⟨2,10,true,(101437/125000)⟩, ⟨3,4,false,(431833/500000)⟩, ⟨4,5,false,(871553/1000000)⟩, ⟨4,13,true,(746537/1000000)⟩, ⟨5,11,false,(265279/500000)⟩, ⟨6,6,true,(3887/31250)⟩, ⟨7,7,false,(320627/500000)⟩, ⟨27,8,false,(54659/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((61977/500000),(227549/500000)), ((124267/1000000),(463141/1000000)), ((33281/62500),(54659/62500)), ((26519/50000),(216291/250000)), ((33281/62500),(431833/500000)), ((569207/1000000),(871553/1000000)), ((3887/31250),(189833/500000)), ((357729/1000000),(320627/500000)), ((78187/125000),(54659/62500)), ((236577/1000000),(317513/500000)), ((101437/125000),1), ((61977/500000),(265279/500000)), ((34909/250000),(238997/500000)), ((746537/1000000),1)]
def cutGroup9 : List Cut := [⟨10,9,true,(236577/1000000)⟩, ⟨11,0,false,(227549/500000)⟩, ⟨11,7,true,(357729/1000000)⟩, ⟨12,9,false,(317513/500000)⟩, ⟨13,6,false,(189833/500000)⟩, ⟨14,8,true,(78187/125000)⟩, ⟨28,0,true,(61977/500000)⟩, ⟨29,11,true,(61977/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((61977/500000),(227549/500000)), ((62199/500000),(115529/250000)), ((8326/15625),(87453/100000)), ((66319/125000),(431833/500000)), ((533003/1000000),(431833/500000)), ((284969/500000),(871553/1000000)), ((3887/31250),(189833/500000)), ((357729/1000000),(320627/500000)), ((78187/125000),(54659/62500)), ((236577/1000000),(317513/500000)), ((101437/125000),1), ((61977/500000),(265279/500000)), ((34909/250000),(238997/500000)), ((746537/1000000),1)]
def cutGroup10 : List Cut := [⟨16,2,false,(87453/100000)⟩, ⟨17,1,true,(62199/500000)⟩, ⟨18,5,true,(284969/500000)⟩, ⟨19,3,false,(431833/500000)⟩, ⟨20,2,true,(8326/15625)⟩, ⟨21,4,true,(533003/1000000)⟩, ⟨22,1,false,(115529/250000)⟩, ⟨22,3,true,(66319/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨30,2,true,(533003/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_bounds p hbox hs hstate44


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-46779404239/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-6660484929/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-12036178039/125000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-9276193537/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((916146903/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-50610621843/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-55180200449/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-13985784029/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-153337/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1692546501/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((7848631797/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42972769433/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((7870316111/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨489, false, (41382567469/62500000000)⟩, ⟨148, false, (92649841381/125000000000)⟩, ⟨358, false, (466997/1000000)⟩, ⟨356, false, (46641227009/62500000000)⟩, ⟨135, false, (27135568549/31250000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨234, false, (80982937989/125000000000)⟩, ⟨89, false, (438023/500000)⟩, ⟨59, false, (31714179269/50000000000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨349, true, (152025482631/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (55180200449/500000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (35727751649/100000000000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (44967221819/125000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨34, true, (170335976897/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (43633494501/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (41382567469/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((41382567469/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (92649841381/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((92649841381/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (466997/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((466997/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (46641227009/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((46641227009/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (27135568549/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((27135568549/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (867349205339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((867349205339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (466997/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((466997/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (237977259267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((237977259267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (82913390399/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((82913390399/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (16241762143/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((16241762143/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (2530051979/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((2530051979/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (435285936487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((435285936487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (163444948749/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((163444948749/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187533/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187533/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (80982937989/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((80982937989/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (438023/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((438023/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (31714179269/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((31714179269/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (322837918967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((322837918967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (102408785209/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((102408785209/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (11558/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((11558/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (747599/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((747599/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (329664023103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329664023103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51586111041/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51586111041/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65379775347/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65379775347/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (27286980117/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((27286980117/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (117335511511/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((117335511511/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (285985584697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-285985584697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (132650794661/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-132650794661/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (533003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-533003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (152025482631/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-152025482631/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26774688071/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26774688071/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (55180200449/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-55180200449/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (35727751649/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-35727751649/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (174140223669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-174140223669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (68967137403/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-68967137403/125000000000))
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
    floor_seed hs (0,5,8) false (44967221819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-44967221819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (533003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-533003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (170335976897/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-170335976897/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (6286760949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-6286760949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (43633494501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-43633494501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 2 3 5 6
def clause : Clause := [[(-1,[235, 678]), (1,[356, 278]), (-1,[256, 378]), (-1,[236, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [51, 48, 28], ⟨128, true, (7409/25000)⟩⟩, ⟨.polynomial 1, [73, 63, 69, 67, 23], ⟨25, true, (42321/200000)⟩⟩, ⟨.polynomial 2, [69, 41, 68, 45, 8], ⟨37, true, (173987/1000000)⟩⟩, ⟨.polynomial 3, [61, 43, 60, 48, 8], ⟨235, true, (65299/250000)⟩⟩, ⟨.polynomial 4, [62, 43, 0, 47, 10], ⟨237, true, (107577/1000000)⟩⟩, ⟨.polynomial 5, [63, 40, 60, 50, 10], ⟨245, true, (110073/500000)⟩⟩, ⟨.polynomial 6, [61, 49, 60, 50, 20], ⟨147, true, (15607/100000)⟩⟩, ⟨.polynomial 7, [61, 48, 60, 50, 21], ⟨479, true, (93641/1000000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (93641/1000000)⟩, ⟨147, true, (15607/100000)⟩, ⟨245, true, (110073/500000)⟩, ⟨237, true, (107577/1000000)⟩, ⟨235, true, (65299/250000)⟩, ⟨37, true, (173987/1000000)⟩, ⟨25, true, (42321/200000)⟩, ⟨128, true, (7409/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 41, 70, 53, 29], ⟨359, true, (96621/500000)⟩⟩, ⟨.polynomial 9, [75, 38, 72, 48, 11], ⟨57, true, (22223/125000)⟩⟩, ⟨.polynomial 10, [65, 47, 61, 54, 22], ⟨146, true, (77329/500000)⟩⟩, ⟨.polynomial 11, [63, 48, 62, 51, 23], ⟨156, true, (63321/500000)⟩⟩, ⟨.polynomial 12, [69, 42, 61, 52, 21], ⟨139, true, (53767/250000)⟩⟩, ⟨.polynomial 13, [68, 43, 62, 48, 22], ⟨149, true, (54379/500000)⟩⟩, ⟨.polynomial 14, [71, 78, 51, 12, 65, 80, 31], ⟨236, true, (29487/200000)⟩⟩, ⟨.polynomial 15, [66, 78, 43, 13, 14, 79, 32], ⟨268, true, (124979/1000000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (124979/1000000)⟩, ⟨236, true, (29487/200000)⟩, ⟨149, true, (54379/500000)⟩, ⟨139, true, (53767/250000)⟩, ⟨156, true, (63321/500000)⟩, ⟨146, true, (77329/500000)⟩, ⟨57, true, (22223/125000)⟩, ⟨359, true, (96621/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 78, 43, 82, 3, 80, 33], ⟨369, true, (73967/500000)⟩⟩, ⟨.polynomial 17, [13, 78, 57, 87, 74, 81, 26], ⟨36, true, (61451/500000)⟩⟩, ⟨.polynomial 18, [63, 79, 53, 0, 62, 82, 22], ⟨46, true, (13251/125000)⟩⟩, ⟨.polynomial 19, [64, 69, 54, 14, 59, 73, 24], ⟨257, true, (40837/250000)⟩⟩, ⟨.polynomial 20, [18, 57, 84, 77, 90, 60, 43], ⟨256, true, (145603/1000000)⟩⟩, ⟨.polynomial 21, [2, 8, 80, 65, 86, 58, 44], ⟨469, true, (150729/1000000)⟩⟩, ⟨.polynomial 22, [86, 9, 81, 62, 84, 59, 45], ⟨569, true, (9131/62500)⟩⟩, ⟨.polynomial 23, [95, 57, 89, 77, 21, 66, 36], ⟨47, true, (20769/200000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (20769/200000)⟩, ⟨569, true, (9131/62500)⟩, ⟨469, true, (150729/1000000)⟩, ⟨256, true, (145603/1000000)⟩, ⟨257, true, (40837/250000)⟩, ⟨46, true, (13251/125000)⟩, ⟨36, true, (61451/500000)⟩, ⟨369, true, (73967/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 50, 88, 60, 6, 53, 27], ⟨78, true, (93329/1000000)⟩⟩, ⟨.polynomial 25, [22, 1, 68], ⟨34, true, (23177/62500)⟩⟩, ⟨.polynomial 26, [8, 85, 9], ⟨39, true, (90959/250000)⟩⟩, ⟨.polynomial 27, [8, 86, 5], ⟨49, true, (349737/1000000)⟩⟩, ⟨.polynomial 28, [92, 87, 5], ⟨59, true, (5189/15625)⟩⟩, ⟨.polynomial 29, [19, 4, 58], ⟨58, true, (364113/1000000)⟩⟩, ⟨.polynomial 30, [25, 84, 73], ⟨234, true, (293577/1000000)⟩⟩, ⟨.polynomial 31, [16, 82, 68], ⟨123, true, (66687/200000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (66687/200000)⟩, ⟨234, true, (293577/1000000)⟩, ⟨58, true, (364113/1000000)⟩, ⟨59, true, (5189/15625)⟩, ⟨49, true, (349737/1000000)⟩, ⟨39, true, (90959/250000)⟩, ⟨34, true, (23177/62500)⟩, ⟨78, true, (93329/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 83, 20], ⟨125, true, (73049/200000)⟩⟩, ⟨.polynomial 33, [13, 79, 62], ⟨258, true, (87337/250000)⟩⟩, ⟨.polynomial 34, [85, 18, 62], ⟨128, true, (310979/1000000)⟩⟩, ⟨.polynomial 35, [80], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 83, 95, 106, 102, 32, 27], ⟨356, true, (27403/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 74, 98, 19, 9, 78, 23], ⟨469, true, (34163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 75, 99, 20, 8, 76, 69], ⟨568, true, (14621/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [59, 28, 100, 20, 111, 8, 7], ⟨236, true, (38011/250000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (38011/250000)⟩, ⟨568, true, (14621/50000)⟩, ⟨469, true, (34163/200000)⟩, ⟨356, true, (27403/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨128, true, (310979/1000000)⟩, ⟨258, true, (87337/250000)⟩, ⟨125, true, (73049/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 28, 101, 104, 111, 34, 95], ⟨246, true, (117717/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [58, 29, 102, 105, 110, 7, 6], ⟨268, true, (166721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [58, 19, 101, 106, 108, 15], ⟨36, true, (16437/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [55, 80, 94, 3, 37, 88, 78], ⟨456, true, (33183/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [55, 33, 95, 3, 54, 45], ⟨468, false, (20169/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [55, 77, 91, 99, 24, 1, 6], ⟨567, true, (106/625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 73, 93, 97, 15, 90, 87], ⟨346, true, (342893/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [54, 74, 94, 98, 101, 40, 39], ⟨467, true, (13181/125000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (13181/125000)⟩, ⟨346, true, (342893/1000000)⟩, ⟨567, true, (106/625)⟩, ⟨468, false, (20169/31250)⟩, ⟨456, true, (33183/200000)⟩, ⟨36, true, (16437/125000)⟩, ⟨268, true, (166721/1000000)⟩, ⟨246, true, (117717/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (13181/125000)⟩, ⟨346, true, (342893/1000000)⟩, ⟨567, true, (106/625)⟩, ⟨468, false, (20169/31250)⟩, ⟨36, true, (16437/125000)⟩, ⟨268, true, (166721/1000000)⟩, ⟨236, true, (38011/250000)⟩, ⟨469, true, (34163/200000)⟩, ⟨356, true, (27403/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨258, true, (87337/250000)⟩, ⟨125, true, (73049/200000)⟩, ⟨123, true, (66687/200000)⟩, ⟨234, true, (293577/1000000)⟩, ⟨59, true, (5189/15625)⟩, ⟨34, true, (23177/62500)⟩, ⟨47, true, (20769/200000)⟩, ⟨46, true, (13251/125000)⟩, ⟨369, true, (73967/500000)⟩, ⟨146, true, (77329/500000)⟩, ⟨147, true, (15607/100000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨59, false, (31714179269/50000000000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19, 22, 24, 29, 31, 37, 41, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 99, 101, 102, 103, 104, 107, 108, 109, 112, 114, 116, 117, 118, 120] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [23, 50, 55, 58, 15, 73], ⟨37, true, (179993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [24, 51, 56, 59, 13, 68, 12], ⟨127, true, (383243/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 44, 50, 2, 15, 8, 70], ⟨237, true, (13041/100000)⟩⟩, ⟨.polynomial 36, [2, 19, 61], ⟨34, true, (188419/500000)⟩⟩, ⟨.polynomial 37, [8, 73, 22], ⟨39, true, (37243/100000)⟩⟩, ⟨.polynomial 38, [22, 74, 12], ⟨49, true, (369823/1000000)⟩⟩, ⟨.polynomial 39, [3, 72, 64], ⟨234, true, (31641/100000)⟩⟩, ⟨.polynomial 40, [13, 71, 60], ⟨123, true, (84511/250000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (84511/250000)⟩, ⟨234, true, (31641/100000)⟩, ⟨49, true, (369823/1000000)⟩, ⟨39, true, (37243/100000)⟩, ⟨34, true, (188419/500000)⟩, ⟨237, true, (13041/100000)⟩, ⟨127, true, (383243/1000000)⟩, ⟨37, true, (179993/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [72, 13, 52], ⟨128, true, (352721/1000000)⟩⟩, ⟨.polynomial 41, [11, 54, 51], ⟨568, true, (889/2500)⟩⟩, ⟨.polynomial 1, [87, 24, 84, 83, 48], ⟨25, true, (54397/250000)⟩⟩, ⟨.polynomial 2, [7, 66, 84, 69, 34], ⟨37, true, (18119/100000)⟩⟩, ⟨.polynomial 3, [5, 68, 4, 72, 34], ⟨235, true, (151589/500000)⟩⟩, ⟨.polynomial 5, [6, 64, 80, 73, 35], ⟨245, true, (56467/250000)⟩⟩, ⟨.polynomial 8, [87, 63, 28, 74, 51], ⟨359, true, (21571/100000)⟩⟩, ⟨.polynomial 12, [7, 61, 78, 71, 41], ⟨139, true, (22183/100000)⟩⟩]
def state7 : List Endpoint := [⟨139, true, (22183/100000)⟩, ⟨359, true, (21571/100000)⟩, ⟨245, true, (56467/250000)⟩, ⟨235, true, (151589/500000)⟩, ⟨37, true, (18119/100000)⟩, ⟨25, true, (54397/250000)⟩, ⟨568, true, (889/2500)⟩, ⟨128, true, (352721/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [7, 62, 79, 63, 42], ⟨189, true, (69323/500000)⟩⟩, ⟨.polynomial 43, [76, 63, 1, 68, 26], ⟨149, true, (27471/250000)⟩⟩, ⟨.polynomial 14, [10, 90, 71, 7, 82, 91, 51], ⟨236, true, (156801/1000000)⟩⟩, ⟨.polynomial 17, [6, 90, 75, 95, 11, 91, 45], ⟨36, true, (134471/1000000)⟩⟩, ⟨.polynomial 18, [80, 91, 71, 0, 79, 92, 29], ⟨46, true, (129799/1000000)⟩⟩, ⟨.polynomial 44, [77, 90, 74, 35, 29, 91, 59], ⟨156, true, (4011/31250)⟩⟩, ⟨.polynomial 19, [82, 20, 73, 19, 78, 88, 44], ⟨257, true, (50093/250000)⟩⟩, ⟨.polynomial 45, [14, 8, 6, 10, 86, 77, 32], ⟨289, true, (27179/100000)⟩⟩]
def state8 : List Endpoint := [⟨289, true, (27179/100000)⟩, ⟨257, true, (50093/250000)⟩, ⟨156, true, (4011/31250)⟩, ⟨46, true, (129799/1000000)⟩, ⟨36, true, (134471/1000000)⟩, ⟨236, true, (156801/1000000)⟩, ⟨149, true, (27471/250000)⟩, ⟨189, true, (69323/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [96, 8, 93, 80, 38, 77, 63], ⟨569, true, (154611/1000000)⟩⟩, ⟨.polynomial 46, [7, 6, 88, 26, 90, 78, 53], ⟨369, true, (166887/1000000)⟩⟩, ⟨.polynomial 47, [75, 14, 40, 84, 20, 81, 63], ⟨379, true, (31141/250000)⟩⟩, ⟨.polynomial 23, [104, 77, 100, 93, 16, 85, 57], ⟨47, true, (52293/500000)⟩⟩, ⟨.polynomial 48, [13, 0, 42, 86, 23, 78, 68], ⟨479, true, (100873/1000000)⟩⟩, ⟨.polynomial 49, [104, 4, 5, 101, 103, 19, 60], ⟨256, true, (31971/200000)⟩⟩, ⟨.polynomial 50, [84, 94, 40, 83, 98, 8, 60], ⟨168, true, (46907/500000)⟩⟩, ⟨.polynomial 51, [91, 74, 82, 5, 90, 6, 40], ⟨469, true, (90761/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (90761/500000)⟩, ⟨168, true, (46907/500000)⟩, ⟨256, true, (31971/200000)⟩, ⟨479, true, (100873/1000000)⟩, ⟨47, true, (52293/500000)⟩, ⟨379, true, (31141/250000)⟩, ⟨369, true, (166887/1000000)⟩, ⟨569, true, (154611/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [20, 4, 90], ⟨34, true, (47347/125000)⟩⟩, ⟨.polynomial 26, [13, 102, 7], ⟨39, true, (197179/500000)⟩⟩, ⟨.polynomial 27, [13, 103, 2], ⟨49, true, (404321/1000000)⟩⟩, ⟨.polynomial 28, [107, 104, 10], ⟨59, true, (340611/1000000)⟩⟩, ⟨.polynomial 31, [17, 100, 89], ⟨123, true, (342801/1000000)⟩⟩, ⟨.polynomial 32, [7, 101, 15], ⟨125, true, (381207/1000000)⟩⟩, ⟨.polynomial 33, [15, 99, 83], ⟨258, true, (96593/250000)⟩⟩, ⟨.polynomial 34, [103, 44, 8], ⟨128, true, (70707/200000)⟩⟩]
def state10 : List Endpoint := [⟨128, true, (70707/200000)⟩, ⟨258, true, (96593/250000)⟩, ⟨125, true, (381207/1000000)⟩, ⟨123, true, (342801/1000000)⟩, ⟨59, true, (340611/1000000)⟩, ⟨49, true, (404321/1000000)⟩, ⟨39, true, (197179/500000)⟩, ⟨34, true, (47347/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨128, true, (70707/200000)⟩, ⟨258, true, (96593/250000)⟩, ⟨125, true, (381207/1000000)⟩, ⟨123, true, (342801/1000000)⟩, ⟨59, true, (340611/1000000)⟩, ⟨49, true, (404321/1000000)⟩, ⟨39, true, (197179/500000)⟩, ⟨34, true, (47347/125000)⟩, ⟨469, true, (90761/500000)⟩, ⟨168, true, (46907/500000)⟩, ⟨256, true, (31971/200000)⟩, ⟨479, true, (100873/1000000)⟩, ⟨47, true, (52293/500000)⟩, ⟨379, true, (31141/250000)⟩, ⟨369, true, (166887/1000000)⟩, ⟨569, true, (154611/1000000)⟩, ⟨156, true, (4011/31250)⟩, ⟨46, true, (129799/1000000)⟩, ⟨359, true, (21571/100000)⟩, ⟨245, true, (56467/250000)⟩, ⟨235, true, (151589/500000)⟩, ⟨568, true, (889/2500)⟩, ⟨234, true, (31641/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨147, true, (15607/100000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨59, false, (31714179269/50000000000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 25, 26, 27, 30, 33, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [62, 13, 11], ⟨349, true, (318437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 67, 74, 81, 78, 21, 19], ⟨356, true, (295913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [43, 26, 77, 19, 83, 24, 5], ⟨236, true, (82081/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,8, false⟩, [42, 11, 76, 20, 43, 29], ⟨468, false, (643451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [42, 20, 79, 80, 83, 5, 4], ⟨268, true, (22273/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [42, 20, 78, 81, 82, 11], ⟨36, true, (135971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [40, 63, 74, 3, 25, 70, 61], ⟨456, true, (166729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [41, 64, 75, 4, 9, 67], ⟨156, true, (65023/500000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (65023/500000)⟩, ⟨456, true, (166729/1000000)⟩, ⟨36, true, (135971/1000000)⟩, ⟨268, true, (22273/125000)⟩, ⟨468, false, (643451/1000000)⟩, ⟨236, true, (82081/500000)⟩, ⟨356, true, (295913/1000000)⟩, ⟨349, true, (318437/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [40, 60, 73, 78, 18, 1, 29], ⟨567, true, (47237/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [39, 18, 4, 77, 44, 32, 67], ⟨356, false, (628439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 58, 76, 78, 32, 73, 9], ⟨346, true, (179807/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [40, 59, 77, 79, 81, 36, 22], ⟨467, true, (53431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [40, 66, 71, 74, 19, 89], ⟨37, true, (7263/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [41, 67, 72, 75, 16, 84, 15], ⟨127, true, (392057/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [10, 61, 66, 2, 36, 11, 86], ⟨237, true, (5423/40000)⟩⟩, ⟨.polynomial 36, [2, 27, 77], ⟨34, true, (379161/1000000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (379161/1000000)⟩, ⟨237, true, (5423/40000)⟩, ⟨127, true, (392057/1000000)⟩, ⟨37, true, (7263/40000)⟩, ⟨467, true, (53431/500000)⟩, ⟨346, true, (179807/500000)⟩, ⟨356, false, (628439/1000000)⟩, ⟨567, true, (47237/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [10, 89, 30], ⟨39, true, (197929/500000)⟩⟩, ⟨.polynomial 39, [2, 87, 79], ⟨234, true, (12863/40000)⟩⟩, ⟨.polynomial 40, [15, 86, 75], ⟨123, true, (175081/500000)⟩⟩, ⟨.polynomial 53, [29, 87, 11], ⟨125, true, (382901/1000000)⟩⟩, ⟨.polynomial 0, [88, 15, 29], ⟨128, true, (182499/500000)⟩⟩, ⟨.polynomial 41, [12, 70, 68], ⟨568, true, (93737/250000)⟩⟩, ⟨.polynomial 1, [103, 26, 100, 99, 65], ⟨25, true, (218547/1000000)⟩⟩, ⟨.polynomial 2, [7, 82, 100, 85, 51], ⟨37, true, (45413/250000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (45413/250000)⟩, ⟨25, true, (218547/1000000)⟩, ⟨568, true, (93737/250000)⟩, ⟨128, true, (182499/500000)⟩, ⟨125, true, (382901/1000000)⟩, ⟨123, true, (175081/500000)⟩, ⟨234, true, (12863/40000)⟩, ⟨39, true, (197929/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [6, 84, 5, 88, 51], ⟨235, true, (1241/4000)⟩⟩, ⟨.polynomial 5, [7, 80, 96, 89, 52], ⟨245, true, (113329/500000)⟩⟩, ⟨.polynomial 8, [103, 79, 30, 90, 68], ⟨359, true, (219313/1000000)⟩⟩, ⟨.polynomial 12, [8, 77, 94, 87, 58], ⟨139, true, (111609/500000)⟩⟩, ⟨.polynomial 42, [7, 78, 95, 79, 59], ⟨189, true, (35013/250000)⟩⟩, ⟨.polynomial 43, [92, 79, 1, 84, 52], ⟨149, true, (5507/50000)⟩⟩, ⟨.polynomial 54, [12, 105, 93, 110, 11, 47, 63], ⟨36, true, (28753/200000)⟩⟩, ⟨.polynomial 18, [95, 106, 86, 0, 94, 107, 54], ⟨46, true, (131509/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (131509/1000000)⟩, ⟨36, true, (28753/200000)⟩, ⟨149, true, (5507/50000)⟩, ⟨189, true, (35013/250000)⟩, ⟨139, true, (111609/500000)⟩, ⟨359, true, (219313/1000000)⟩, ⟨245, true, (113329/500000)⟩, ⟨235, true, (1241/4000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨46, true, (131509/1000000)⟩, ⟨36, true, (28753/200000)⟩, ⟨149, true, (5507/50000)⟩, ⟨189, true, (35013/250000)⟩, ⟨139, true, (111609/500000)⟩, ⟨359, true, (219313/1000000)⟩, ⟨245, true, (113329/500000)⟩, ⟨235, true, (1241/4000)⟩, ⟨37, true, (45413/250000)⟩, ⟨25, true, (218547/1000000)⟩, ⟨568, true, (93737/250000)⟩, ⟨128, true, (182499/500000)⟩, ⟨125, true, (382901/1000000)⟩, ⟨123, true, (175081/500000)⟩, ⟨234, true, (12863/40000)⟩, ⟨39, true, (197929/500000)⟩, ⟨237, true, (5423/40000)⟩, ⟨127, true, (392057/1000000)⟩, ⟨346, true, (179807/500000)⟩, ⟨356, false, (628439/1000000)⟩, ⟨268, true, (22273/125000)⟩, ⟨236, true, (82081/500000)⟩, ⟨356, true, (295913/1000000)⟩, ⟨258, true, (96593/250000)⟩, ⟨59, true, (340611/1000000)⟩, ⟨49, true, (404321/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 27, 29, 30, 33, 36, 37, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [61, 73, 58, 24, 22, 74, 44], ⟨156, true, (131777/1000000)⟩⟩, ⟨.polynomial 19, [66, 18, 57, 17, 62, 71, 30], ⟨257, true, (203997/1000000)⟩⟩, ⟨.polynomial 45, [13, 7, 5, 9, 69, 61, 28], ⟨289, true, (69813/250000)⟩⟩, ⟨.polynomial 22, [79, 7, 76, 64, 27, 61, 48], ⟨569, true, (156019/1000000)⟩⟩, ⟨.polynomial 46, [6, 25, 71, 22, 73, 62, 39], ⟨369, true, (173223/1000000)⟩⟩, ⟨.polynomial 47, [59, 13, 29, 68, 30, 65, 48], ⟨379, true, (130697/1000000)⟩⟩, ⟨.polynomial 23, [87, 61, 83, 76, 15, 69, 43], ⟨47, true, (20941/200000)⟩⟩, ⟨.polynomial 48, [12, 0, 31, 70, 22, 62, 53], ⟨479, true, (104737/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (104737/1000000)⟩, ⟨47, true, (20941/200000)⟩, ⟨379, true, (130697/1000000)⟩, ⟨369, true, (173223/1000000)⟩, ⟨569, true, (156019/1000000)⟩, ⟨289, true, (69813/250000)⟩, ⟨257, true, (203997/1000000)⟩, ⟨156, true, (131777/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [69, 78, 20, 71, 21, 63, 45], ⟨147, true, (39241/250000)⟩⟩, ⟨.polynomial 49, [88, 5, 6, 85, 87, 19, 47], ⟨256, true, (166971/1000000)⟩⟩, ⟨.polynomial 50, [69, 78, 33, 68, 82, 9, 47], ⟨168, true, (98829/1000000)⟩⟩, ⟨.polynomial 51, [76, 60, 67, 6, 75, 7, 37], ⟨469, true, (91867/500000)⟩⟩, ⟨.polynomial 56, [19, 60, 2, 69, 33, 62, 31], ⟨278, true, (18983/200000)⟩⟩, ⟨.polynomial 25, [21, 6, 76], ⟨34, true, (379357/1000000)⟩⟩, ⟨.polynomial 26, [15, 87, 9], ⟨39, true, (102497/250000)⟩⟩, ⟨.polynomial 27, [15, 88, 3], ⟨49, true, (408243/1000000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (408243/1000000)⟩, ⟨39, true, (102497/250000)⟩, ⟨34, true, (379357/1000000)⟩, ⟨278, true, (18983/200000)⟩, ⟨469, true, (91867/500000)⟩, ⟨168, true, (98829/1000000)⟩, ⟨256, true, (166971/1000000)⟩, ⟨147, true, (39241/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [92, 89, 12], ⟨59, true, (342019/1000000)⟩⟩, ⟨.polynomial 32, [7, 85, 16], ⟨125, true, (97937/250000)⟩⟩, ⟨.polynomial 33, [16, 5, 68], ⟨258, true, (48989/125000)⟩⟩, ⟨.polynomial 34, [87, 39, 8], ⟨128, true, (370013/1000000)⟩⟩, ⟨.polynomial 52, [83, 14, 12], ⟨349, true, (164217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 87, 94, 101, 98, 28, 26], ⟨356, true, (299489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [64, 49, 97, 22, 103, 36, 35], ⟨236, true, (166671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,8, false⟩, [63, 11, 96, 23, 64, 51], ⟨468, false, (643289/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, false, (643289/1000000)⟩, ⟨236, true, (166671/1000000)⟩, ⟨356, true, (299489/1000000)⟩, ⟨349, true, (164217/500000)⟩, ⟨128, true, (370013/1000000)⟩, ⟨258, true, (48989/125000)⟩, ⟨125, true, (97937/250000)⟩, ⟨59, true, (342019/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [63, 23, 99, 100, 103, 5, 4], ⟨268, true, (36271/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [61, 83, 93, 2, 31, 90, 81], ⟨456, true, (166841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [60, 79, 13, 96, 16, 0, 36], ⟨567, true, (196741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [59, 16, 2, 95, 64, 53, 86], ⟨356, false, (78541/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 77, 94, 96, 42, 92, 7], ⟨346, true, (182357/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [60, 78, 95, 97, 99, 20, 21], ⟨467, true, (107791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [60, 85, 90, 93, 16, 107], ⟨37, true, (181691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [61, 86, 91, 94, 44, 102, 13], ⟨127, true, (199293/500000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (199293/500000)⟩, ⟨37, true, (181691/1000000)⟩, ⟨467, true, (107791/1000000)⟩, ⟨346, true, (182357/500000)⟩, ⟨356, false, (78541/125000)⟩, ⟨567, true, (196741/1000000)⟩, ⟨456, true, (166841/1000000)⟩, ⟨268, true, (36271/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨127, true, (199293/500000)⟩, ⟨37, true, (181691/1000000)⟩, ⟨467, true, (107791/1000000)⟩, ⟨346, true, (182357/500000)⟩, ⟨356, false, (78541/125000)⟩, ⟨567, true, (196741/1000000)⟩, ⟨268, true, (36271/200000)⟩, ⟨468, false, (643289/1000000)⟩, ⟨236, true, (166671/1000000)⟩, ⟨356, true, (299489/1000000)⟩, ⟨258, true, (48989/125000)⟩, ⟨125, true, (97937/250000)⟩, ⟨59, true, (342019/1000000)⟩, ⟨49, true, (408243/1000000)⟩, ⟨39, true, (102497/250000)⟩, ⟨168, true, (98829/1000000)⟩, ⟨47, true, (20941/200000)⟩, ⟨46, true, (131509/1000000)⟩, ⟨234, true, (12863/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 21, 25, 32, 46, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [7, 41, 46, 2, 18, 8, 65], ⟨237, true, (27339/200000)⟩⟩, ⟨.polynomial 36, [2, 17, 57], ⟨34, true, (94849/250000)⟩⟩, ⟨.polynomial 39, [1, 65, 58], ⟨234, true, (64539/200000)⟩⟩, ⟨.polynomial 40, [11, 64, 54], ⟨123, true, (352671/1000000)⟩⟩, ⟨.polynomial 0, [65, 10, 19], ⟨128, true, (5831/15625)⟩⟩, ⟨.polynomial 41, [10, 48, 46], ⟨568, true, (382741/1000000)⟩⟩, ⟨.polynomial 1, [80, 18, 77, 76, 43], ⟨25, true, (109353/500000)⟩⟩, ⟨.polynomial 2, [5, 60, 77, 63, 30], ⟨37, true, (181699/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (181699/1000000)⟩, ⟨25, true, (109353/500000)⟩, ⟨568, true, (382741/1000000)⟩, ⟨128, true, (5831/15625)⟩, ⟨123, true, (352671/1000000)⟩, ⟨234, true, (64539/200000)⟩, ⟨34, true, (94849/250000)⟩, ⟨237, true, (27339/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 3, [5, 62, 4, 66, 30], ⟨235, true, (62349/200000)⟩⟩, ⟨.polynomial 5, [6, 58, 73, 67, 31], ⟨245, true, (226829/1000000)⟩⟩, ⟨.polynomial 8, [80, 57, 22, 68, 46], ⟨359, true, (219909/1000000)⟩⟩, ⟨.polynomial 12, [7, 55, 71, 65, 37], ⟨139, true, (44701/200000)⟩⟩, ⟨.polynomial 42, [7, 56, 72, 57, 38], ⟨189, true, (140989/1000000)⟩⟩, ⟨.polynomial 43, [70, 57, 1, 62, 32], ⟨149, true, (6887/62500)⟩⟩, ⟨.polynomial 54, [11, 82, 71, 87, 10, 31, 42], ⟨36, true, (144951/1000000)⟩⟩, ⟨.polynomial 18, [73, 83, 64, 0, 72, 84, 34], ⟨46, true, (131727/1000000)⟩⟩]
def state20 : List Endpoint := [⟨46, true, (131727/1000000)⟩, ⟨36, true, (144951/1000000)⟩, ⟨149, true, (6887/62500)⟩, ⟨189, true, (140989/1000000)⟩, ⟨139, true, (44701/200000)⟩, ⟨359, true, (219909/1000000)⟩, ⟨245, true, (226829/1000000)⟩, ⟨235, true, (62349/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [70, 82, 67, 28, 25, 83, 53], ⟨156, true, (66169/500000)⟩⟩, ⟨.polynomial 19, [75, 17, 66, 16, 71, 80, 39], ⟨257, true, (206269/1000000)⟩⟩, ⟨.polynomial 45, [13, 7, 5, 9, 78, 70, 37], ⟨289, true, (141373/500000)⟩⟩, ⟨.polynomial 22, [88, 7, 85, 73, 31, 70, 57], ⟨569, true, (7813/50000)⟩⟩, ⟨.polynomial 46, [6, 28, 80, 23, 82, 71, 48], ⟨369, true, (10949/62500)⟩⟩, ⟨.polynomial 47, [68, 13, 33, 77, 34, 74, 57], ⟨379, true, (26291/200000)⟩⟩, ⟨.polynomial 23, [96, 70, 92, 85, 15, 78, 52], ⟨47, true, (4189/40000)⟩⟩, ⟨.polynomial 48, [12, 0, 35, 79, 37, 71, 62], ⟨479, true, (26617/250000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (26617/250000)⟩, ⟨47, true, (4189/40000)⟩, ⟨379, true, (26291/200000)⟩, ⟨369, true, (10949/62500)⟩, ⟨569, true, (7813/50000)⟩, ⟨289, true, (141373/500000)⟩, ⟨257, true, (206269/1000000)⟩, ⟨156, true, (66169/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [78, 87, 35, 80, 20, 72, 54], ⟨147, true, (39593/250000)⟩⟩, ⟨.polynomial 49, [97, 5, 6, 94, 96, 19, 56], ⟨256, true, (169851/1000000)⟩⟩, ⟨.polynomial 50, [78, 87, 36, 77, 91, 9, 56], ⟨168, true, (19917/200000)⟩⟩, ⟨.polynomial 51, [85, 69, 76, 6, 84, 7, 46], ⟨469, true, (184273/1000000)⟩⟩, ⟨.polynomial 56, [19, 69, 2, 78, 36, 71, 32], ⟨278, true, (95951/1000000)⟩⟩, ⟨.polynomial 25, [21, 6, 85], ⟨34, true, (11857/31250)⟩⟩, ⟨.polynomial 26, [15, 96, 9], ⟨39, true, (82627/200000)⟩⟩, ⟨.polynomial 27, [15, 97, 3], ⟨49, true, (409/1000)⟩⟩]
def state22 : List Endpoint := [⟨49, true, (409/1000)⟩, ⟨39, true, (82627/200000)⟩, ⟨34, true, (11857/31250)⟩, ⟨278, true, (95951/1000000)⟩, ⟨469, true, (184273/1000000)⟩, ⟨168, true, (19917/200000)⟩, ⟨256, true, (169851/1000000)⟩, ⟨147, true, (39593/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [101, 98, 12], ⟨59, true, (17113/50000)⟩⟩, ⟨.polynomial 32, [7, 94, 16], ⟨125, true, (395189/1000000)⟩⟩, ⟨.polynomial 33, [16, 5, 77], ⟨258, true, (19761/50000)⟩⟩, ⟨.polynomial 34, [96, 41, 8], ⟨128, true, (18697/50000)⟩⟩, ⟨.polynomial 52, [92, 14, 12], ⟨349, true, (330923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 96, 103, 110, 107, 28, 26], ⟨356, true, (60029/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 58, 106, 22, 112, 35, 34], ⟨236, true, (167327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,8, false⟩, [72, 11, 105, 23, 73, 60], ⟨468, false, (160817/250000)⟩⟩]
def state23 : List Endpoint := [⟨468, false, (160817/250000)⟩, ⟨236, true, (167327/1000000)⟩, ⟨356, true, (60029/200000)⟩, ⟨349, true, (330923/1000000)⟩, ⟨128, true, (18697/50000)⟩, ⟨258, true, (19761/50000)⟩, ⟨125, true, (395189/1000000)⟩, ⟨59, true, (17113/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨468, false, (160817/250000)⟩, ⟨236, true, (167327/1000000)⟩, ⟨356, true, (60029/200000)⟩, ⟨349, true, (330923/1000000)⟩, ⟨128, true, (18697/50000)⟩, ⟨258, true, (19761/50000)⟩, ⟨125, true, (395189/1000000)⟩, ⟨59, true, (17113/50000)⟩, ⟨49, true, (409/1000)⟩, ⟨39, true, (82627/200000)⟩, ⟨34, true, (11857/31250)⟩, ⟨278, true, (95951/1000000)⟩, ⟨168, true, (19917/200000)⟩, ⟨256, true, (169851/1000000)⟩, ⟨147, true, (39593/250000)⟩, ⟨479, true, (26617/250000)⟩, ⟨47, true, (4189/40000)⟩, ⟨156, true, (66169/500000)⟩, ⟨46, true, (131727/1000000)⟩, ⟨245, true, (226829/1000000)⟩, ⟨568, true, (382741/1000000)⟩, ⟨123, true, (352671/1000000)⟩, ⟨234, true, (64539/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 23, 24, 30, 34, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [36, 17, 72, 73, 76, 5, 4], ⟨268, true, (182397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 56, 66, 2, 20, 63, 54], ⟨456, true, (33373/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [33, 52, 13, 69, 15, 0, 22], ⟨567, true, (19829/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [32, 15, 2, 68, 37, 26, 59], ⟨356, false, (628291/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [32, 50, 67, 69, 26, 65, 7], ⟨346, true, (182941/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [33, 51, 68, 70, 72, 19, 20], ⟨467, true, (21681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [33, 58, 63, 66, 16, 80], ⟨37, true, (36341/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [34, 59, 64, 67, 28, 75, 13], ⟨127, true, (400781/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (400781/1000000)⟩, ⟨37, true, (36341/200000)⟩, ⟨467, true, (21681/200000)⟩, ⟨346, true, (182941/500000)⟩, ⟨356, false, (628291/1000000)⟩, ⟨567, true, (19829/100000)⟩, ⟨456, true, (33373/200000)⟩, ⟨268, true, (182397/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [8, 53, 58, 2, 30, 9, 77], ⟨237, true, (136953/1000000)⟩⟩, ⟨.polynomial 36, [2, 25, 69], ⟨34, true, (37943/100000)⟩⟩, ⟨.polynomial 39, [1, 77, 70], ⟨234, true, (322953/1000000)⟩⟩, ⟨.polynomial 40, [12, 76, 66], ⟨123, true, (353327/1000000)⟩⟩, ⟨.polynomial 0, [77, 11, 24], ⟨128, true, (187491/500000)⟩⟩, ⟨.polynomial 41, [10, 60, 58], ⟨568, true, (38429/100000)⟩⟩, ⟨.polynomial 1, [92, 21, 89, 88, 55], ⟨25, true, (218733/1000000)⟩⟩, ⟨.polynomial 2, [5, 72, 89, 75, 42], ⟨37, true, (90853/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (90853/500000)⟩, ⟨25, true, (218733/1000000)⟩, ⟨568, true, (38429/100000)⟩, ⟨128, true, (187491/500000)⟩, ⟨123, true, (353327/1000000)⟩, ⟨234, true, (322953/1000000)⟩, ⟨34, true, (37943/100000)⟩, ⟨237, true, (136953/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [5, 74, 4, 78, 42], ⟨235, true, (62423/200000)⟩⟩, ⟨.polynomial 5, [6, 70, 85, 79, 43], ⟨245, true, (56717/250000)⟩⟩, ⟨.polynomial 8, [92, 69, 25, 80, 58], ⟨359, true, (220011/1000000)⟩⟩, ⟨.polynomial 12, [7, 67, 83, 77, 49], ⟨139, true, (11179/50000)⟩⟩, ⟨.polynomial 42, [7, 68, 84, 69, 50], ⟨189, true, (28239/200000)⟩⟩, ⟨.polynomial 43, [82, 69, 1, 74, 44], ⟨149, true, (55103/500000)⟩⟩, ⟨.polynomial 54, [11, 94, 83, 99, 10, 40, 54], ⟨36, true, (72583/500000)⟩⟩, ⟨.polynomial 18, [85, 95, 76, 0, 84, 96, 46], ⟨46, true, (131767/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (131767/1000000)⟩, ⟨36, true, (72583/500000)⟩, ⟨149, true, (55103/500000)⟩, ⟨189, true, (28239/200000)⟩, ⟨139, true, (11179/50000)⟩, ⟨359, true, (220011/1000000)⟩, ⟨245, true, (56717/250000)⟩, ⟨235, true, (62423/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [82, 94, 79, 31, 26, 95, 65], ⟨156, true, (132439/1000000)⟩⟩, ⟨.polynomial 19, [87, 17, 78, 16, 83, 92, 51], ⟨257, true, (103507/500000)⟩⟩, ⟨.polynomial 45, [13, 7, 5, 9, 90, 82, 49], ⟨289, true, (283509/1000000)⟩⟩, ⟨.polynomial 22, [100, 7, 97, 85, 34, 82, 69], ⟨569, true, (31261/200000)⟩⟩, ⟨.polynomial 46, [6, 29, 92, 23, 94, 83, 60], ⟨369, true, (35129/200000)⟩⟩, ⟨.polynomial 47, [80, 13, 36, 89, 37, 86, 69], ⟨379, true, (131597/1000000)⟩⟩, ⟨.polynomial 23, [108, 82, 104, 97, 15, 90, 64], ⟨47, true, (13091/125000)⟩⟩, ⟨.polynomial 48, [12, 0, 38, 91, 40, 83, 74], ⟨479, true, (53421/500000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (53421/500000)⟩, ⟨47, true, (13091/125000)⟩, ⟨379, true, (131597/1000000)⟩, ⟨369, true, (35129/200000)⟩, ⟨569, true, (31261/200000)⟩, ⟨289, true, (283509/1000000)⟩, ⟨257, true, (103507/500000)⟩, ⟨156, true, (132439/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (53421/500000)⟩, ⟨47, true, (13091/125000)⟩, ⟨379, true, (131597/1000000)⟩, ⟨369, true, (35129/200000)⟩, ⟨569, true, (31261/200000)⟩, ⟨289, true, (283509/1000000)⟩, ⟨257, true, (103507/500000)⟩, ⟨156, true, (132439/1000000)⟩, ⟨46, true, (131767/1000000)⟩, ⟨36, true, (72583/500000)⟩, ⟨359, true, (220011/1000000)⟩, ⟨245, true, (56717/250000)⟩, ⟨235, true, (62423/200000)⟩, ⟨37, true, (90853/500000)⟩, ⟨568, true, (38429/100000)⟩, ⟨123, true, (353327/1000000)⟩, ⟨234, true, (322953/1000000)⟩, ⟨356, false, (628291/1000000)⟩, ⟨268, true, (182397/1000000)⟩, ⟨236, true, (167327/1000000)⟩, ⟨258, true, (19761/50000)⟩, ⟨125, true, (395189/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 20, 21, 28, 31, 33, 37, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [57, 66, 21, 59, 15, 51, 33], ⟨147, true, (993/6250)⟩⟩, ⟨.polynomial 49, [76, 5, 6, 73, 75, 15, 35], ⟨256, true, (170431/1000000)⟩⟩, ⟨.polynomial 50, [57, 66, 22, 56, 70, 9, 35], ⟨168, true, (12501/125000)⟩⟩, ⟨.polynomial 51, [64, 48, 55, 6, 63, 7, 25], ⟨469, true, (23049/125000)⟩⟩, ⟨.polynomial 56, [16, 48, 2, 57, 23, 50, 21], ⟨278, true, (48097/500000)⟩⟩, ⟨.polynomial 25, [18, 6, 64], ⟨34, true, (189717/500000)⟩⟩, ⟨.polynomial 26, [15, 75, 9], ⟨39, true, (413811/1000000)⟩⟩, ⟨.polynomial 27, [15, 76, 3], ⟨49, true, (409159/1000000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (409159/1000000)⟩, ⟨39, true, (413811/1000000)⟩, ⟨34, true, (189717/500000)⟩, ⟨278, true, (48097/500000)⟩, ⟨469, true, (23049/125000)⟩, ⟨168, true, (12501/125000)⟩, ⟨256, true, (170431/1000000)⟩, ⟨147, true, (993/6250)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [80, 77, 12], ⟨59, true, (68461/200000)⟩⟩, ⟨.polynomial 32, [7, 73, 16], ⟨125, true, (39587/100000)⟩⟩, ⟨.polynomial 33, [16, 5, 56], ⟨258, true, (24763/62500)⟩⟩, ⟨.polynomial 34, [75, 29, 8], ⟨128, true, (75081/200000)⟩⟩, ⟨.polynomial 52, [71, 14, 12], ⟨349, true, (331439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 75, 82, 89, 86, 25, 23], ⟨356, true, (7507/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [52, 37, 85, 22, 91, 30, 29], ⟨236, true, (167489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,8, false⟩, [51, 11, 84, 23, 52, 39], ⟨468, false, (10051/15625)⟩⟩]
def state29 : List Endpoint := [⟨468, false, (10051/15625)⟩, ⟨236, true, (167489/1000000)⟩, ⟨356, true, (7507/25000)⟩, ⟨349, true, (331439/1000000)⟩, ⟨128, true, (75081/200000)⟩, ⟨258, true, (24763/62500)⟩, ⟨125, true, (39587/100000)⟩, ⟨59, true, (68461/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [51, 23, 87, 88, 91, 5, 4], ⟨268, true, (182751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [49, 71, 81, 2, 28, 78, 69], ⟨456, true, (166871/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [48, 67, 13, 84, 16, 0, 32], ⟨567, true, (993/5000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [47, 16, 2, 83, 52, 41, 74], ⟨356, false, (628279/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 65, 82, 84, 36, 80, 7], ⟨346, true, (18307/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [48, 66, 83, 85, 87, 20, 21], ⟨467, true, (108577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [48, 73, 78, 81, 16, 95], ⟨37, true, (181707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [49, 74, 79, 82, 38, 90, 13], ⟨127, true, (401311/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (401311/1000000)⟩, ⟨37, true, (181707/1000000)⟩, ⟨467, true, (108577/1000000)⟩, ⟨346, true, (18307/50000)⟩, ⟨356, false, (628279/1000000)⟩, ⟨567, true, (993/5000)⟩, ⟨456, true, (166871/1000000)⟩, ⟨268, true, (182751/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [8, 68, 73, 2, 40, 9, 92], ⟨237, true, (68507/500000)⟩⟩, ⟨.polynomial 39, [0, 91, 84], ⟨234, true, (161507/500000)⟩⟩, ⟨.polynomial 40, [11, 90, 80], ⟨123, true, (353489/1000000)⟩⟩, ⟨.polynomial 0, [91, 10, 24], ⟨128, true, (375759/1000000)⟩⟩, ⟨.polynomial 41, [9, 74, 72], ⟨568, true, (1923/5000)⟩⟩, ⟨.polynomial 1, [106, 20, 103, 102, 69], ⟨25, true, (109369/500000)⟩⟩, ⟨.polynomial 3, [4, 87, 3, 91, 55], ⟨235, true, (62441/200000)⟩⟩, ⟨.polynomial 5, [5, 83, 98, 92, 56], ⟨245, true, (113439/500000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (113439/500000)⟩, ⟨235, true, (62441/200000)⟩, ⟨25, true, (109369/500000)⟩, ⟨568, true, (1923/5000)⟩, ⟨128, true, (375759/1000000)⟩, ⟨123, true, (353489/1000000)⟩, ⟨234, true, (161507/500000)⟩, ⟨237, true, (68507/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨245, true, (113439/500000)⟩, ⟨235, true, (62441/200000)⟩, ⟨25, true, (109369/500000)⟩, ⟨568, true, (1923/5000)⟩, ⟨128, true, (375759/1000000)⟩, ⟨123, true, (353489/1000000)⟩, ⟨234, true, (161507/500000)⟩, ⟨237, true, (68507/500000)⟩, ⟨127, true, (401311/1000000)⟩, ⟨37, true, (181707/1000000)⟩, ⟨346, true, (18307/50000)⟩, ⟨356, false, (628279/1000000)⟩, ⟨268, true, (182751/1000000)⟩, ⟨236, true, (167489/1000000)⟩, ⟨356, true, (7507/25000)⟩, ⟨258, true, (24763/62500)⟩, ⟨125, true, (39587/100000)⟩, ⟨59, true, (68461/200000)⟩, ⟨49, true, (409159/1000000)⟩, ⟨39, true, (413811/1000000)⟩, ⟨46, true, (131767/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨489, false, (41382567469/62500000000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨248, false, (2530051979/3906250000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨123, false, (163444948749/250000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨49, false, (102408785209/125000000000)⟩, ⟨48, false, (11558/15625)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨29, false, (117335511511/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 21, 22, 23, 24, 25, 40, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [72, 49, 17, 60, 38], ⟨359, true, (22003/100000)⟩⟩, ⟨.polynomial 12, [6, 47, 63, 57, 29], ⟨139, true, (223599/1000000)⟩⟩, ⟨.polynomial 42, [6, 48, 64, 49, 30], ⟨189, true, (35321/250000)⟩⟩, ⟨.polynomial 43, [62, 49, 1, 54, 24], ⟨149, true, (11021/100000)⟩⟩, ⟨.polynomial 54, [10, 74, 63, 79, 9, 24, 34], ⟨36, true, (72607/500000)⟩⟩, ⟨.polynomial 18, [65, 75, 56, 0, 64, 76, 26], ⟨46, true, (2059/15625)⟩⟩, ⟨.polynomial 44, [62, 74, 59, 23, 20, 75, 45], ⟨156, true, (6623/50000)⟩⟩, ⟨.polynomial 19, [67, 15, 58, 14, 63, 72, 31], ⟨257, true, (103597/500000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (103597/500000)⟩, ⟨156, true, (6623/50000)⟩, ⟨46, true, (2059/15625)⟩, ⟨36, true, (72607/500000)⟩, ⟨149, true, (11021/100000)⟩, ⟨189, true, (35321/250000)⟩, ⟨139, true, (223599/1000000)⟩, ⟨359, true, (22003/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [12, 7, 5, 9, 70, 62, 29], ⟨289, true, (70953/250000)⟩⟩, ⟨.polynomial 22, [80, 7, 77, 65, 26, 62, 49], ⟨569, true, (78157/500000)⟩⟩, ⟨.polynomial 46, [6, 23, 72, 20, 74, 63, 40], ⟨369, true, (43937/250000)⟩⟩, ⟨.polynomial 47, [60, 20, 28, 69, 29, 66, 49], ⟨379, true, (65813/500000)⟩⟩, ⟨.polynomial 23, [88, 62, 84, 77, 14, 70, 44], ⟨47, true, (104729/1000000)⟩⟩, ⟨.polynomial 48, [12, 0, 30, 71, 32, 63, 54], ⟨479, true, (106921/1000000)⟩⟩, ⟨.polynomial 55, [70, 79, 30, 72, 19, 64, 46], ⟨147, true, (19873/125000)⟩⟩, ⟨.polynomial 49, [89, 5, 6, 86, 88, 18, 48], ⟨256, true, (170563/1000000)⟩⟩]
def state33 : List Endpoint := [⟨256, true, (170563/1000000)⟩, ⟨147, true, (19873/125000)⟩, ⟨479, true, (106921/1000000)⟩, ⟨47, true, (104729/1000000)⟩, ⟨379, true, (65813/500000)⟩, ⟨369, true, (43937/250000)⟩, ⟨569, true, (78157/500000)⟩, ⟨289, true, (70953/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [70, 79, 31, 69, 83, 9, 48], ⟨168, true, (100133/1000000)⟩⟩, ⟨.polynomial 51, [77, 61, 68, 6, 76, 7, 38], ⟨469, true, (184417/1000000)⟩⟩, ⟨.polynomial 56, [19, 61, 2, 70, 31, 63, 29], ⟨278, true, (96253/1000000)⟩⟩, ⟨.polynomial 26, [14, 87, 8], ⟨39, true, (206981/500000)⟩⟩, ⟨.polynomial 28, [91, 88, 10], ⟨59, true, (171157/500000)⟩⟩, ⟨.polynomial 32, [5, 84, 14], ⟨125, true, (396023/1000000)⟩⟩, ⟨.polynomial 33, [14, 3, 67], ⟨258, true, (396447/1000000)⟩⟩, ⟨.polynomial 34, [86, 35, 6], ⟨128, true, (93971/250000)⟩⟩]
def state34 : List Endpoint := [⟨128, true, (93971/250000)⟩, ⟨258, true, (396447/1000000)⟩, ⟨125, true, (396023/1000000)⟩, ⟨59, true, (171157/500000)⟩, ⟨39, true, (206981/500000)⟩, ⟨278, true, (96253/1000000)⟩, ⟨469, true, (184417/1000000)⟩, ⟨168, true, (100133/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [82, 12, 10], ⟨349, true, (331547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 86, 93, 100, 97, 26, 24], ⟨356, true, (300309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [63, 48, 96, 20, 102, 32, 31], ⟨236, true, (20941/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,8, false⟩, [62, 9, 95, 21, 63, 50], ⟨468, false, (643263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [62, 21, 98, 99, 102, 5, 4], ⟨268, true, (91427/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 82, 92, 2, 29, 89, 80], ⟨456, true, (20859/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [59, 78, 11, 95, 14, 0, 33], ⟨567, true, (24833/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [58, 14, 2, 94, 63, 52, 85], ⟨356, false, (25131/40000)⟩⟩]
def state35 : List Endpoint := [⟨356, false, (25131/40000)⟩, ⟨567, true, (24833/125000)⟩, ⟨456, true, (20859/125000)⟩, ⟨268, true, (91427/500000)⟩, ⟨468, false, (643263/1000000)⟩, ⟨236, true, (20941/125000)⟩, ⟨356, true, (300309/1000000)⟩, ⟨349, true, (331547/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨356, false, (25131/40000)⟩, ⟨567, true, (24833/125000)⟩, ⟨268, true, (91427/500000)⟩, ⟨468, false, (643263/1000000)⟩, ⟨236, true, (20941/125000)⟩, ⟨356, true, (300309/1000000)⟩, ⟨349, true, (331547/1000000)⟩, ⟨258, true, (396447/1000000)⟩, ⟨125, true, (396023/1000000)⟩, ⟨59, true, (171157/500000)⟩, ⟨39, true, (206981/500000)⟩, ⟨168, true, (100133/1000000)⟩, ⟨147, true, (19873/125000)⟩, ⟨479, true, (106921/1000000)⟩, ⟨47, true, (104729/1000000)⟩, ⟨46, true, (2059/15625)⟩, ⟨149, true, (11021/100000)⟩, ⟨123, true, (353489/1000000)⟩, ⟨234, true, (161507/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨134, false, (867349205339/1000000000000)⟩, ⟨345, false, (466997/1000000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨89, false, (438023/500000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨39, false, (51586111041/62500000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (285985584697/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132650794661/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (174140223669/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (68967137403/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 19, 26, 28, 37, 38, 53, 54, 56, 57, 58, 59, 60, 62, 64, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [23, 36, 53, 55, 18, 51, 6], ⟨346, true, (366199/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [24, 37, 54, 56, 58, 13, 14], ⟨467, true, (108613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [24, 44, 49, 52, 19, 60, 10], ⟨127, true, (401439/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [6, 38, 43, 1, 21, 7, 62], ⟨237, true, (137029/1000000)⟩⟩, ⟨.polynomial 39, [0, 61, 54], ⟨234, true, (323029/1000000)⟩⟩, ⟨.polynomial 40, [9, 60, 50], ⟨123, true, (44191/125000)⟩⟩, ⟨.polynomial 0, [61, 8, 17], ⟨128, true, (375987/1000000)⟩⟩, ⟨.polynomial 41, [8, 44, 42], ⟨568, true, (48083/125000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (48083/125000)⟩, ⟨128, true, (375987/1000000)⟩, ⟨123, true, (44191/125000)⟩, ⟨234, true, (323029/1000000)⟩, ⟨237, true, (137029/1000000)⟩, ⟨127, true, (401439/1000000)⟩, ⟨467, true, (108613/1000000)⟩, ⟨346, true, (366199/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 3, [3, 56, 2, 60, 29], ⟨235, true, (156113/500000)⟩⟩, ⟨.polynomial 8, [73, 50, 18, 61, 40], ⟨359, true, (110017/500000)⟩⟩, ⟨.polynomial 12, [4, 48, 64, 58, 35], ⟨139, true, (223603/1000000)⟩⟩, ⟨.polynomial 42, [4, 49, 65, 50, 36], ⟨189, true, (14131/100000)⟩⟩, ⟨.polynomial 54, [7, 74, 63, 79, 6, 27, 38], ⟨36, true, (5809/40000)⟩⟩, ⟨.polynomial 18, [65, 75, 56, 0, 64, 76, 32], ⟨46, true, (65889/500000)⟩⟩, ⟨.polynomial 44, [62, 74, 59, 23, 19, 75, 46], ⟨156, true, (8279/62500)⟩⟩, ⟨.polynomial 19, [67, 12, 58, 11, 63, 72, 36], ⟨257, true, (103619/500000)⟩⟩]
def state37 : List Endpoint := [⟨257, true, (103619/500000)⟩, ⟨156, true, (8279/62500)⟩, ⟨46, true, (65889/500000)⟩, ⟨36, true, (5809/40000)⟩, ⟨189, true, (14131/100000)⟩, ⟨139, true, (223603/1000000)⟩, ⟨359, true, (110017/500000)⟩, ⟨235, true, (156113/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [9, 6, 4, 7, 70, 62, 35], ⟨289, true, (283899/1000000)⟩⟩, ⟨.polynomial 22, [80, 6, 77, 65, 26, 62, 50], ⟨569, true, (39079/250000)⟩⟩, ⟨.polynomial 46, [34, 22, 72, 17, 74, 63, 44], ⟨369, true, (43943/250000)⟩⟩, ⟨.polynomial 48, [9, 33, 28, 69, 29, 61, 53], ⟨479, true, (106939/1000000)⟩⟩, ⟨.polynomial 55, [68, 77, 28, 70, 14, 62, 47], ⟨147, true, (4969/31250)⟩⟩, ⟨.polynomial 49, [87, 3, 4, 84, 86, 13, 49], ⟨256, true, (170593/1000000)⟩⟩, ⟨.polynomial 50, [68, 77, 29, 67, 81, 7, 49], ⟨168, true, (100163/1000000)⟩⟩, ⟨.polynomial 56, [14, 58, 1, 67, 27, 60, 23], ⟨278, true, (96267/1000000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (96267/1000000)⟩, ⟨168, true, (100163/1000000)⟩, ⟨256, true, (170593/1000000)⟩, ⟨147, true, (4969/31250)⟩, ⟨479, true, (106939/1000000)⟩, ⟨369, true, (43943/250000)⟩, ⟨569, true, (39079/250000)⟩, ⟨289, true, (283899/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨278, true, (96267/1000000)⟩, ⟨168, true, (100163/1000000)⟩, ⟨256, true, (170593/1000000)⟩, ⟨147, true, (4969/31250)⟩, ⟨479, true, (106939/1000000)⟩, ⟨369, true, (43943/250000)⟩, ⟨569, true, (39079/250000)⟩, ⟨257, true, (103619/500000)⟩, ⟨156, true, (8279/62500)⟩, ⟨46, true, (65889/500000)⟩, ⟨36, true, (5809/40000)⟩, ⟨123, true, (44191/125000)⟩, ⟨234, true, (323029/1000000)⟩, ⟨268, true, (91427/500000)⟩, ⟨468, false, (643263/1000000)⟩, ⟨47, true, (104729/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77329/500000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨128, false, (82913390399/100000000000)⟩, ⟨125, false, (16241762143/20000000000)⟩, ⟨124, false, (435285936487/500000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨15, false, (322837918967/500000000000)⟩, ⟨14, false, (747599/1000000)⟩, ⟨45, false, (329664023103/500000000000)⟩, ⟨13, false, (65379775347/100000000000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26774688071/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨28, true, (6286760949/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 18, 19, 26, 27, 38, 43, 44, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 90, 91, 92] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [10, 49, 5], ⟨39, true, (413997/1000000)⟩⟩, ⟨.polynomial 28, [52, 50, 7], ⟨59, true, (85579/250000)⟩⟩, ⟨.polynomial 32, [4, 48, 10], ⟨125, true, (396057/1000000)⟩⟩, ⟨.polynomial 33, [10, 3, 33], ⟨258, true, (79301/200000)⟩⟩, ⟨.polynomial 34, [50, 17, 5], ⟨128, true, (376017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [29, 22, 55, 14, 60, 17, 16], ⟨236, true, (83769/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [29, 14, 56, 57, 59, 2, 1], ⟨268, true, (91441/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [26, 8, 0, 53, 29, 23, 44], ⟨356, false, (314137/500000)⟩⟩]
def state39 : List Endpoint := [⟨356, false, (314137/500000)⟩, ⟨268, true, (91441/500000)⟩, ⟨236, true, (83769/500000)⟩, ⟨128, true, (376017/1000000)⟩, ⟨258, true, (79301/200000)⟩, ⟨125, true, (396057/1000000)⟩, ⟨59, true, (85579/250000)⟩, ⟨39, true, (413997/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [26, 37, 52, 54, 55, 11, 12], ⟨467, true, (108621/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [23, 37, 41, 0, 21, 3, 57], ⟨237, true, (17129/125000)⟩⟩, ⟨.polynomial 39, [0, 57, 51], ⟨234, true, (40379/125000)⟩⟩, ⟨.polynomial 40, [5, 57, 47], ⟨123, true, (176769/500000)⟩⟩, ⟨.polynomial 8, [64, 45, 10, 55, 37], ⟨359, true, (44007/200000)⟩⟩, ⟨.polynomial 12, [1, 44, 58, 52, 33], ⟨139, true, (55901/250000)⟩⟩, ⟨.polynomial 54, [3, 64, 56, 68, 2, 23, 35], ⟨36, true, (36307/250000)⟩⟩, ⟨.polynomial 22, [66, 1, 64, 54, 13, 51, 41], ⟨569, true, (156317/1000000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (156317/1000000)⟩, ⟨36, true, (36307/250000)⟩, ⟨139, true, (55901/250000)⟩, ⟨359, true, (44007/200000)⟩, ⟨123, true, (176769/500000)⟩, ⟨234, true, (40379/125000)⟩, ⟨237, true, (17129/125000)⟩, ⟨467, true, (108621/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨569, true, (156317/1000000)⟩, ⟨36, true, (36307/250000)⟩, ⟨359, true, (44007/200000)⟩, ⟨123, true, (176769/500000)⟩, ⟨356, false, (314137/500000)⟩, ⟨125, true, (396057/1000000)⟩, ⟨59, true, (85579/250000)⟩, ⟨39, true, (413997/1000000)⟩, ⟨47, true, (104729/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨129, false, (237977259267/500000000000)⟩, ⟨235, false, (187533/250000)⟩, ⟨35, false, (27286980117/31250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (533003/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (533003/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 3, 4, 8, 13, 14, 15, 31, 32, 34, 38, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [2, 8, 6, 25, 7, 18, 12], ⟨479, true, (106943/1000000)⟩⟩, ⟨.polynomial 55, [24, 30, 6, 26, 4, 19, 12], ⟨147, true, (79507/500000)⟩⟩, ⟨.polynomial 24, [36, 15, 35, 21, 3, 17, 6], ⟨78, true, (114161/1000000)⟩⟩, ⟨.polynomial 28, [36, 34, 3], ⟨59, true, (342317/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [14, 18, 30, 32, 33, 2, 3], ⟨467, true, (108623/1000000)⟩⟩, ⟨.polynomial 57, [0, 22, 18], ⟨468, true, (294623/1000000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (294623/1000000)⟩, ⟨467, true, (108623/1000000)⟩, ⟨59, true, (342317/1000000)⟩, ⟨78, true, (114161/1000000)⟩, ⟨147, true, (79507/500000)⟩, ⟨479, true, (106943/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-342317/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-294623/1000000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-114161/1000000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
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

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (342317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((342317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (294623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((294623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (114161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((114161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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

def terminalBox : Box := [((4963/40000),(90733/200000)), ((4981/40000),(92223/200000)), ((266749/500000),(13657/15625)), ((265357/500000),(862201/1000000)), ((266749/500000),(862201/1000000)), ((114127/200000),(870907/1000000)), ((62261/500000),(374907/1000000)), ((179213/500000),(40027/62500)), ((626421/1000000),(13657/15625)), ((238217/1000000),(158033/250000)), ((812421/1000000),1), ((4963/40000),(525909/1000000)), ((70897/500000),(29477/62500)), ((749023/1000000),1)]

def box0 : Box := [((61989/500000),(227549/500000)), ((62199/500000),(115529/250000)), ((533003/1000000),(27321/31250)), ((66319/125000),(431833/500000)), ((533003/1000000),(862859/1000000)), ((284969/500000),(435599/500000)), ((3887/31250),(189833/500000)), ((357729/1000000),(320627/500000)), ((78187/125000),(54659/62500)), ((236577/1000000),(317513/500000)), ((812003/1000000),1), ((61989/500000),(265279/500000)), ((17603/125000),(472903/1000000)), ((746537/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(61989/500000)⟩, ⟨1,12,false,(472903/1000000)⟩, ⟨2,11,true,(61989/500000)⟩, ⟨3,12,true,(17603/125000)⟩, ⟨4,2,false,(27321/31250)⟩, ⟨5,10,true,(812003/1000000)⟩, ⟨6,4,false,(862859/1000000)⟩, ⟨7,5,false,(435599/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61989/500000),(113577/250000)), ((62199/500000),(115529/250000)), ((533003/1000000),(27321/31250)), ((66319/125000),(431833/500000)), ((533003/1000000),(862859/1000000)), ((284969/500000),(435599/500000)), ((124461/1000000),(189833/500000)), ((179059/500000),(640801/1000000)), ((78187/125000),(27321/31250)), ((238139/1000000),(317513/500000)), ((812003/1000000),1), ((61989/500000),(527191/1000000)), ((17603/125000),(472903/1000000)), ((186977/250000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(186977/250000)⟩, ⟨8,11,false,(527191/1000000)⟩, ⟨9,6,true,(124461/1000000)⟩, ⟨10,7,false,(640801/1000000)⟩, ⟨11,8,false,(27321/31250)⟩, ⟨12,9,true,(238139/1000000)⟩, ⟨13,0,false,(113577/250000)⟩, ⟨13,7,true,(179059/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6201/50000),(113577/250000)), ((31117/250000),(115529/250000)), ((533003/1000000),(27321/31250)), ((66319/125000),(862859/1000000)), ((533003/1000000),(862859/1000000)), ((570327/1000000),(435599/500000)), ((124461/1000000),(376029/1000000)), ((179059/500000),(640801/1000000)), ((626003/1000000),(27321/31250)), ((238139/1000000),(3959/6250)), ((812003/1000000),1), ((6201/50000),(527191/1000000)), ((17603/125000),(472903/1000000)), ((186977/250000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(3959/6250)⟩, ⟨15,6,false,(376029/1000000)⟩, ⟨16,8,true,(626003/1000000)⟩, ⟨17,0,true,(6201/50000)⟩, ⟨18,11,true,(6201/50000)⟩, ⟨19,1,true,(31117/250000)⟩, ⟨20,5,true,(570327/1000000)⟩, ⟨21,3,false,(862859/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1938/15625),(113577/250000)), ((31117/250000),(230783/500000)), ((21331/40000),(27321/31250)), ((6633/12500),(862859/1000000)), ((21331/40000),(862859/1000000)), ((570327/1000000),(435599/500000)), ((124461/1000000),(376029/1000000)), ((179059/500000),(640801/1000000)), ((626003/1000000),(27321/31250)), ((238139/1000000),(3959/6250)), ((812003/1000000),1), ((1938/15625),(527191/1000000)), ((17603/125000),(59009/125000)), ((186977/250000),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(5331/10000)⟩, ⟨23,4,true,(21331/40000)⟩, ⟨24,1,false,(230783/500000)⟩, ⟨24,3,true,(6633/12500)⟩, ⟨25,2,true,(21331/40000)⟩, ⟨0,0,true,(1938/15625)⟩, ⟨1,12,false,(59009/125000)⟩, ⟨2,11,true,(1938/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1938/15625),(113577/250000)), ((31117/250000),(230783/500000)), ((21331/40000),(6993/8000)), ((6633/12500),(862859/1000000)), ((21331/40000),(862429/1000000)), ((570327/1000000),(27219/31250)), ((124501/1000000),(376029/1000000)), ((179059/500000),(640801/1000000)), ((626003/1000000),(27321/31250)), ((238139/1000000),(3959/6250)), ((32491/40000),1), ((1938/15625),(105271/200000)), ((70729/500000),(59009/125000)), ((374319/500000),1)]
def cutGroup4 : List Cut := [⟨3,12,true,(70729/500000)⟩, ⟨4,2,false,(6993/8000)⟩, ⟨5,10,true,(32491/40000)⟩, ⟨6,4,false,(862429/1000000)⟩, ⟨7,5,false,(27219/31250)⟩, ⟨7,13,true,(374319/500000)⟩, ⟨8,11,false,(105271/200000)⟩, ⟨9,6,true,(124501/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1938/15625),(453887/1000000)), ((31117/250000),(230783/500000)), ((21331/40000),(6993/8000)), ((6633/12500),(862859/1000000)), ((21331/40000),(862429/1000000)), ((570327/1000000),(27219/31250)), ((124501/1000000),(5864/15625)), ((179161/500000),(640559/1000000)), ((25051/40000),(6993/8000)), ((238193/1000000),(126517/200000)), ((32491/40000),1), ((1938/15625),(105271/200000)), ((70729/500000),(59009/125000)), ((374319/500000),1)]
def cutGroup5 : List Cut := [⟨10,7,false,(640559/1000000)⟩, ⟨11,8,false,(6993/8000)⟩, ⟨12,9,true,(238193/1000000)⟩, ⟨13,0,false,(453887/1000000)⟩, ⟨13,7,true,(179161/500000)⟩, ⟨14,9,false,(126517/200000)⟩, ⟨15,6,false,(5864/15625)⟩, ⟨16,8,true,(25051/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15507/125000),(453887/1000000)), ((24901/200000),(461271/1000000)), ((21331/40000),(6993/8000)), ((8292/15625),(862429/1000000)), ((533421/1000000),(862429/1000000)), ((570531/1000000),(27219/31250)), ((124501/1000000),(5864/15625)), ((179161/500000),(640559/1000000)), ((25051/40000),(6993/8000)), ((238193/1000000),(126517/200000)), ((32491/40000),1), ((15507/125000),(105271/200000)), ((70729/500000),(59009/125000)), ((374319/500000),1)]
def cutGroup6 : List Cut := [⟨17,0,true,(15507/125000)⟩, ⟨18,11,true,(15507/125000)⟩, ⟨19,1,true,(24901/200000)⟩, ⟨20,5,true,(570531/1000000)⟩, ⟨21,3,false,(862429/1000000)⟩, ⟨23,4,true,(533421/1000000)⟩, ⟨24,1,false,(461271/1000000)⟩, ⟨24,3,true,(8292/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15507/125000),(453887/1000000)), ((24901/200000),(461271/1000000)), ((533421/1000000),(13657/15625)), ((8292/15625),(862429/1000000)), ((533421/1000000),(862201/1000000)), ((570531/1000000),(870907/1000000)), ((124501/1000000),(5864/15625)), ((179161/500000),(640559/1000000)), ((25051/40000),(6993/8000)), ((238193/1000000),(126517/200000)), ((812421/1000000),1), ((15507/125000),(105271/200000)), ((70897/500000),(29477/62500)), ((749023/1000000),1)]
def cutGroup7 : List Cut := [⟨25,2,true,(533421/1000000)⟩, ⟨1,12,false,(29477/62500)⟩, ⟨3,12,true,(70897/500000)⟩, ⟨4,2,false,(13657/15625)⟩, ⟨5,10,true,(812421/1000000)⟩, ⟨6,4,false,(862201/1000000)⟩, ⟨7,5,false,(870907/1000000)⟩, ⟨7,13,true,(749023/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15507/125000),(90733/200000)), ((24901/200000),(461271/1000000)), ((533421/1000000),(13657/15625)), ((8292/15625),(862429/1000000)), ((533421/1000000),(862201/1000000)), ((570531/1000000),(870907/1000000)), ((62261/500000),(5864/15625)), ((179213/500000),(40027/62500)), ((25051/40000),(13657/15625)), ((238217/1000000),(158033/250000)), ((812421/1000000),1), ((15507/125000),(525909/1000000)), ((70897/500000),(29477/62500)), ((749023/1000000),1)]
def cutGroup8 : List Cut := [⟨8,11,false,(525909/1000000)⟩, ⟨9,6,true,(62261/500000)⟩, ⟨10,7,false,(40027/62500)⟩, ⟨11,8,false,(13657/15625)⟩, ⟨12,9,true,(238217/1000000)⟩, ⟨13,0,false,(90733/200000)⟩, ⟨13,7,true,(179213/500000)⟩, ⟨14,9,false,(158033/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((4963/40000),(90733/200000)), ((4981/40000),(461271/1000000)), ((533421/1000000),(13657/15625)), ((8292/15625),(862201/1000000)), ((266749/500000),(862201/1000000)), ((114127/200000),(870907/1000000)), ((62261/500000),(374907/1000000)), ((179213/500000),(40027/62500)), ((626421/1000000),(13657/15625)), ((238217/1000000),(158033/250000)), ((812421/1000000),1), ((4963/40000),(525909/1000000)), ((70897/500000),(29477/62500)), ((749023/1000000),1)]
def cutGroup9 : List Cut := [⟨15,6,false,(374907/1000000)⟩, ⟨16,8,true,(626421/1000000)⟩, ⟨17,0,true,(4963/40000)⟩, ⟨18,11,true,(4963/40000)⟩, ⟨19,1,true,(4981/40000)⟩, ⟨20,5,true,(114127/200000)⟩, ⟨21,3,false,(862201/1000000)⟩, ⟨23,4,true,(266749/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨24,1,false,(92223/200000)⟩, ⟨24,3,true,(265357/500000)⟩, ⟨25,2,true,(266749/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  exact coordinate_bounds p hbox hs hstate41


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmmp
