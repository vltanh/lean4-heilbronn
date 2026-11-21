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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppm

/-! The scalar contradiction of the HA/RE route Rpmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmm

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5345332535351/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20706750450057/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1111044081651/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2615226809109/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((21202225123803/1380500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5783803440891/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨469, false, (1778931/3137500)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (47231639527/88000000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((49064331/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (47231639527/88000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((47231639527/88000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (3294199257/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3294199257/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (10468752189/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10468752189/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 6
def clause : Clause := [[(-1,[25, 146]), (1,[256, 14]), (-1,[56, 124]), (-1,[26, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (1,[268, 347]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (-1,[678, 24]), (1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,3,6,8⟩
def clause : Clause := [[(-1,[234, 468]), (-1,[246, 348]), (1,[248, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    signed_clause hs C80.terms (by
      have h := p.upper_area.1
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 56, 45], ⟨27, false, (63/125)⟩⟩, ⟨.polynomial 1, [4, 35, 31], ⟨347, false, (284329/1000000)⟩⟩, ⟨.polynomial 2, [66, 55, 62, 60, 19], ⟨25, true, (41819/200000)⟩⟩, ⟨.polynomial 3, [61, 55, 60, 57, 15], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 4, [53, 48, 52, 50, 9], ⟨234, true, (108161/1000000)⟩⟩, ⟨.polynomial 5, [64, 39, 63, 42, 8], ⟨37, true, (16067/100000)⟩⟩, ⟨.polynomial 6, [1, 41, 55, 45, 8], ⟨235, true, (154171/1000000)⟩⟩, ⟨.polynomial 7, [4, 36, 60, 54, 23], ⟨259, true, (28199/200000)⟩⟩]
def state0 : List Endpoint := [⟨259, true, (28199/200000)⟩, ⟨235, true, (154171/1000000)⟩, ⟨37, true, (16067/100000)⟩, ⟨234, true, (108161/1000000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (41819/200000)⟩, ⟨347, false, (284329/1000000)⟩, ⟨27, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 38, 42, 39, 11], ⟨157, true, (25831/200000)⟩⟩, ⟨.polynomial 9, [55, 42, 51, 47, 19], ⟨146, true, (3201/20000)⟩⟩, ⟨.polynomial 10, [53, 43, 52, 45, 20], ⟨156, true, (24879/200000)⟩⟩, ⟨.polynomial 11, [60, 36, 52, 46, 17], ⟨139, true, (10349/50000)⟩⟩, ⟨.polynomial 12, [58, 37, 53, 43, 18], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 13, [62, 67, 46, 10, 55, 71, 25], ⟨236, true, (71707/500000)⟩⟩, ⟨.polynomial 14, [61, 66, 45, 75, 60, 68, 20], ⟨46, true, (24299/200000)⟩⟩, ⟨.polynomial 15, [62, 66, 46, 75, 61, 68, 21], ⟨49, true, (302659/1000000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (302659/1000000)⟩, ⟨46, true, (24299/200000)⟩, ⟨236, true, (71707/500000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨139, true, (10349/50000)⟩, ⟨156, true, (24879/200000)⟩, ⟨146, true, (3201/20000)⟩, ⟨157, true, (25831/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 50, 61, 74, 72, 9, 19], ⟨27, true, (95193/500000)⟩⟩, ⟨.polynomial 17, [71, 5, 67, 52, 70, 50, 35], ⟨569, true, (35779/250000)⟩⟩, ⟨.polynomial 18, [47, 12, 71, 55, 2, 52, 34], ⟨379, true, (100053/1000000)⟩⟩, ⟨.polynomial 19, [16, 9, 73, 65, 80, 50, 34], ⟨256, true, (36353/250000)⟩⟩, ⟨.polynomial 20, [12, 76, 73, 65, 80, 50, 40], ⟨479, true, (23553/250000)⟩⟩, ⟨.polynomial 21, [7, 47, 53, 66, 69, 49, 19], ⟨268, true, (53873/500000)⟩⟩, ⟨.polynomial 22, [17, 13, 68, 56, 71, 52, 24], ⟨257, true, (119177/1000000)⟩⟩, ⟨.polynomial 23, [70, 46, 54, 63, 69, 5, 29], ⟨469, true, (81467/500000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (81467/500000)⟩, ⟨257, true, (119177/1000000)⟩, ⟨268, true, (53873/500000)⟩, ⟨479, true, (23553/250000)⟩, ⟨256, true, (36353/250000)⟩, ⟨379, true, (100053/1000000)⟩, ⟨569, true, (35779/250000)⟩, ⟨27, true, (95193/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 80, 69], ⟨24, true, (188193/500000)⟩⟩, ⟨.polynomial 25, [19, 81, 62], ⟨34, true, (34667/100000)⟩⟩, ⟨.polynomial 26, [11, 78, 16], ⟨14, true, (74909/200000)⟩⟩, ⟨.polynomial 27, [12, 77, 3], ⟨49, true, (377429/1000000)⟩⟩, ⟨.polynomial 28, [82, 80, 17], ⟨15, true, (62079/200000)⟩⟩, ⟨.polynomial 29, [83, 79, 11], ⟨59, true, (82279/250000)⟩⟩, ⟨.polynomial 30, [16, 72, 63], ⟨123, true, (164707/500000)⟩⟩, ⟨.polynomial 31, [76, 8, 61], ⟨245, true, (305177/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (305177/1000000)⟩, ⟨123, true, (164707/500000)⟩, ⟨59, true, (82279/250000)⟩, ⟨15, true, (62079/200000)⟩, ⟨49, true, (377429/1000000)⟩, ⟨14, true, (74909/200000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (188193/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [40, 74, 22], ⟨246, false, (124689/200000)⟩⟩, ⟨.polynomial 33, [13, 75, 22], ⟨125, true, (362807/1000000)⟩⟩, ⟨.polynomial 34, [76, 12, 58], ⟨128, true, (146873/500000)⟩⟩, ⟨.polynomial 35, [72, 16, 14], ⟨349, true, (57453/200000)⟩⟩, ⟨.polynomial 36, [11, 50], ⟨28, true, (99343/1000000)⟩⟩, ⟨.polynomial 37, [5, 38], ⟨258, true, (3771/20000)⟩⟩, ⟨.polynomial 38, [65, 5], ⟨248, true, (108969/1000000)⟩⟩, ⟨.polynomial 39, [78], ⟨135, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨248, true, (108969/1000000)⟩, ⟨258, true, (3771/20000)⟩, ⟨28, true, (99343/1000000)⟩, ⟨349, true, (57453/200000)⟩, ⟨128, true, (146873/500000)⟩, ⟨125, true, (362807/1000000)⟩, ⟨246, false, (124689/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [61, 85, 96, 23, 13, 86], ⟨147, true, (144021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [60, 78, 97, 35, 12, 76, 72], ⟨157, true, (1903/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 75, 94, 38, 14, 6, 29], ⟨469, true, (44593/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [58, 33, 95, 28, 13, 72, 68], ⟨569, true, (143187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 33, 96, 98, 19, 12, 90], ⟨246, true, (93347/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [57, 34, 97, 99, 8, 7, 10], ⟨268, true, (69653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [58, 35, 98, 100, 102, 76, 5], ⟨467, true, (100189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [57, 80, 89, 33, 42, 55], ⟨246, false, (307119/500000)⟩⟩]
def state5 : List Endpoint := [⟨246, false, (307119/500000)⟩, ⟨467, true, (100189/1000000)⟩, ⟨268, true, (69653/500000)⟩, ⟨246, true, (93347/250000)⟩, ⟨569, true, (143187/1000000)⟩, ⟨469, true, (44593/250000)⟩, ⟨157, true, (1903/10000)⟩, ⟨147, true, (144021/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨246, false, (307119/500000)⟩, ⟨467, true, (100189/1000000)⟩, ⟨268, true, (69653/500000)⟩, ⟨246, true, (93347/250000)⟩, ⟨569, true, (143187/1000000)⟩, ⟨469, true, (44593/250000)⟩, ⟨157, true, (1903/10000)⟩, ⟨135, false, (721/1000)⟩, ⟨248, true, (108969/1000000)⟩, ⟨125, true, (362807/1000000)⟩, ⟨245, true, (305177/1000000)⟩, ⟨123, true, (164707/500000)⟩, ⟨14, true, (74909/200000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (188193/500000)⟩, ⟨256, true, (36353/250000)⟩, ⟨46, true, (24299/200000)⟩, ⟨236, true, (71707/500000)⟩, ⟨146, true, (3201/20000)⟩, ⟨234, true, (108161/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (47231639527/88000000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 16, 17, 21, 22, 23, 28, 33, 34, 38, 43, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 66, 67, 69, 70, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 96, 98, 100, 102, 103, 104, 106, 108, 109, 110, 112] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [30, 45, 54, 17, 9, 47], ⟨156, true, (393/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [29, 19, 55, 4, 20, 12], ⟨236, true, (151807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [25, 45, 48, 51, 15, 65], ⟨37, true, (86641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [26, 46, 49, 52, 1, 6, 18], ⟨267, true, (38351/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [27, 47, 50, 53, 49, 22, 3], ⟨167, true, (22547/200000)⟩⟩, ⟨.polynomial 40, [61, 29], ⟨249, true, (202681/500000)⟩⟩, ⟨.polynomial 41, [7, 1], ⟨124, true, (359887/500000)⟩⟩, ⟨.polynomial 42, [4, 69, 56], ⟨34, true, (179641/500000)⟩⟩]
def state6 : List Endpoint := [⟨34, true, (179641/500000)⟩, ⟨124, true, (359887/500000)⟩, ⟨249, true, (202681/500000)⟩, ⟨167, true, (22547/200000)⟩, ⟨267, true, (38351/200000)⟩, ⟨37, true, (86641/500000)⟩, ⟨236, true, (151807/1000000)⟩, ⟨156, true, (393/3125)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 43, [24, 66, 13], ⟨49, true, (392867/1000000)⟩⟩, ⟨.polynomial 44, [69, 68, 8], ⟨15, true, (3897/12500)⟩⟩, ⟨.polynomial 45, [70, 68, 14], ⟨59, true, (329187/1000000)⟩⟩, ⟨.polynomial 46, [9, 65, 56], ⟨123, true, (337807/1000000)⟩⟩, ⟨.polynomial 47, [67, 8, 13], ⟨246, true, (24059/62500)⟩⟩, ⟨.polynomial 48, [28, 67, 12], ⟨125, true, (91043/250000)⟩⟩, ⟨.polynomial 49, [68, 16, 53], ⟨128, true, (162653/500000)⟩⟩, ⟨.polynomial 50, [16, 56, 53], ⟨468, true, (286189/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (286189/1000000)⟩, ⟨128, true, (162653/500000)⟩, ⟨125, true, (91043/250000)⟩, ⟨246, true, (24059/62500)⟩, ⟨123, true, (337807/1000000)⟩, ⟨59, true, (329187/1000000)⟩, ⟨15, true, (3897/12500)⟩, ⟨49, true, (392867/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 51, [35, 70, 4, 3, 44], ⟨236, true, (39959/250000)⟩⟩, ⟨.polynomial 4, [5, 25, 74, 10, 42], ⟨234, true, (124011/1000000)⟩⟩, ⟨.polynomial 52, [0, 71, 6, 12, 46], ⟨239, true, (195703/1000000)⟩⟩, ⟨.polynomial 53, [6, 4, 27, 73, 47], ⟨268, true, (154431/1000000)⟩⟩, ⟨.polynomial 5, [12, 66, 83, 69, 43], ⟨37, true, (5493/31250)⟩⟩, ⟨.polynomial 6, [3, 68, 9, 72, 43], ⟨235, true, (182469/1000000)⟩⟩, ⟨.polynomial 54, [34, 77, 84, 15, 59], ⟨147, true, (29499/200000)⟩⟩, ⟨.polynomial 55, [85, 17, 14, 78, 60], ⟨479, true, (107587/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (107587/1000000)⟩, ⟨147, true, (29499/200000)⟩, ⟨235, true, (182469/1000000)⟩, ⟨37, true, (5493/31250)⟩, ⟨268, true, (154431/1000000)⟩, ⟨239, true, (195703/1000000)⟩, ⟨234, true, (124011/1000000)⟩, ⟨236, true, (39959/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 56, [87, 68, 14, 75, 31], ⟨45, true, (211371/1000000)⟩⟩, ⟨.polynomial 9, [18, 70, 79, 75, 55], ⟨146, true, (163681/1000000)⟩⟩, ⟨.polynomial 10, [12, 71, 80, 73, 56], ⟨156, true, (1968/15625)⟩⟩, ⟨.polynomial 11, [15, 67, 80, 74, 53], ⟨139, true, (26687/125000)⟩⟩, ⟨.polynomial 12, [21, 68, 81, 72, 54], ⟨149, true, (120807/1000000)⟩⟩, ⟨.polynomial 57, [93, 71, 18, 23, 62], ⟨259, true, (189897/1000000)⟩⟩, ⟨.polynomial 14, [40, 89, 74, 95, 23, 90, 56], ⟨46, true, (31813/250000)⟩⟩, ⟨.polynomial 58, [78, 86, 37, 13, 77, 24, 60], ⟨137, true, (40521/200000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (40521/200000)⟩, ⟨46, true, (31813/250000)⟩, ⟨259, true, (189897/1000000)⟩, ⟨149, true, (120807/1000000)⟩, ⟨139, true, (26687/125000)⟩, ⟨156, true, (1968/15625)⟩, ⟨146, true, (163681/1000000)⟩, ⟨45, true, (211371/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 59, [7, 84, 74, 97, 21, 19, 65], ⟨256, true, (184701/1000000)⟩⟩, ⟨.polynomial 16, [47, 79, 88, 96, 95, 11, 56], ⟨27, true, (107619/500000)⟩⟩, ⟨.polynomial 17, [94, 6, 92, 81, 23, 79, 69], ⟨569, true, (75553/500000)⟩⟩, ⟨.polynomial 18, [77, 14, 24, 84, 26, 81, 69], ⟨379, true, (121011/1000000)⟩⟩, ⟨.polynomial 22, [18, 42, 29, 82, 24, 79, 58], ⟨257, true, (69569/500000)⟩⟩, ⟨.polynomial 24, [3, 99, 92], ⟨24, true, (200619/500000)⟩⟩, ⟨.polynomial 25, [17, 100, 87], ⟨34, true, (22611/62500)⟩⟩, ⟨.polynomial 26, [8, 98, 13], ⟨14, true, (383933/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (383933/1000000)⟩, ⟨34, true, (22611/62500)⟩, ⟨24, true, (200619/500000)⟩, ⟨257, true, (69569/500000)⟩, ⟨379, true, (121011/1000000)⟩, ⟨569, true, (75553/500000)⟩, ⟨27, true, (107619/500000)⟩, ⟨256, true, (184701/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨14, true, (383933/1000000)⟩, ⟨34, true, (22611/62500)⟩, ⟨24, true, (200619/500000)⟩, ⟨257, true, (69569/500000)⟩, ⟨379, true, (121011/1000000)⟩, ⟨569, true, (75553/500000)⟩, ⟨27, true, (107619/500000)⟩, ⟨256, true, (184701/1000000)⟩, ⟨137, true, (40521/200000)⟩, ⟨46, true, (31813/250000)⟩, ⟨259, true, (189897/1000000)⟩, ⟨149, true, (120807/1000000)⟩, ⟨156, true, (1968/15625)⟩, ⟨479, true, (107587/1000000)⟩, ⟨147, true, (29499/200000)⟩, ⟨37, true, (5493/31250)⟩, ⟨268, true, (154431/1000000)⟩, ⟨239, true, (195703/1000000)⟩, ⟨234, true, (124011/1000000)⟩, ⟨236, true, (39959/250000)⟩, ⟨468, true, (286189/1000000)⟩, ⟨124, true, (359887/500000)⟩, ⟨249, true, (202681/500000)⟩, ⟨246, false, (307119/500000)⟩, ⟨469, true, (44593/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 22, 23, 24, 33, 34, 40, 45, 47, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [9, 61, 24], ⟨49, true, (12457/31250)⟩⟩, ⟨.polynomial 28, [64, 63, 13], ⟨15, true, (19497/62500)⟩⟩, ⟨.polynomial 29, [65, 63, 7], ⟨59, true, (168553/500000)⟩⟩, ⟨.polynomial 30, [22, 61, 53], ⟨123, true, (86459/250000)⟩⟩, ⟨.polynomial 31, [63, 7, 52], ⟨245, true, (162569/500000)⟩⟩, ⟨.polynomial 33, [12, 63, 17], ⟨125, true, (403653/1000000)⟩⟩, ⟨.polynomial 34, [64, 22, 50], ⟨128, true, (340431/1000000)⟩⟩, ⟨.polynomial 60, [61, 15, 21], ⟨134, true, (4431/10000)⟩⟩]
def state11 : List Endpoint := [⟨134, true, (4431/10000)⟩, ⟨128, true, (340431/1000000)⟩, ⟨125, true, (403653/1000000)⟩, ⟨245, true, (162569/500000)⟩, ⟨123, true, (86459/250000)⟩, ⟨59, true, (168553/500000)⟩, ⟨15, true, (19497/62500)⟩, ⟨49, true, (12457/31250)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [62, 12, 21], ⟨349, true, (160799/500000)⟩⟩, ⟨.polynomial 38, [29, 32], ⟨248, true, (114353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [52, 69, 75, 16, 10, 31], ⟨147, true, (3719/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [53, 70, 76, 17, 10, 33], ⟨479, true, (108363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [53, 66, 77, 27, 10, 64, 61], ⟨157, true, (7619/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [50, 25, 75, 76, 15, 8, 34], ⟨246, true, (395269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [51, 26, 76, 77, 79, 62, 3], ⟨467, true, (100857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [50, 65, 73, 34, 33, 48], ⟨246, false, (153001/250000)⟩⟩]
def state12 : List Endpoint := [⟨246, false, (153001/250000)⟩, ⟨467, true, (100857/1000000)⟩, ⟨246, true, (395269/1000000)⟩, ⟨157, true, (7619/40000)⟩, ⟨479, true, (108363/1000000)⟩, ⟨147, true, (3719/25000)⟩, ⟨248, true, (114353/1000000)⟩, ⟨349, true, (160799/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [51, 66, 74, 35, 37, 8], ⟨146, true, (81931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 67, 75, 36, 39, 8, 28], ⟨469, true, (189197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 68, 76, 37, 12, 70], ⟨156, true, (26303/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [52, 2, 77, 5, 37, 15], ⟨236, true, (84559/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [53, 3, 78, 6, 10, 13], ⟨268, true, (20707/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [50, 69, 72, 75, 22, 87], ⟨37, true, (176269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 70, 73, 76, 2, 8, 29], ⟨267, true, (216917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 71, 74, 77, 40, 45, 33], ⟨279, true, (233649/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (233649/1000000)⟩, ⟨267, true, (216917/1000000)⟩, ⟨37, true, (176269/1000000)⟩, ⟨268, true, (20707/125000)⟩, ⟨236, true, (84559/500000)⟩, ⟨156, true, (26303/200000)⟩, ⟨469, true, (189197/1000000)⟩, ⟨146, true, (81931/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [53, 72, 75, 78, 74, 7, 5], ⟨167, true, (114627/1000000)⟩⟩, ⟨.polynomial 41, [10, 0], ⟨124, true, (361167/500000)⟩⟩, ⟨.polynomial 42, [4, 91, 80], ⟨34, true, (362269/1000000)⟩⟩, ⟨.polynomial 61, [36, 89, 10], ⟨14, true, (192057/500000)⟩⟩, ⟨.polynomial 43, [37, 89, 10], ⟨49, true, (409449/1000000)⟩⟩, ⟨.polynomial 44, [92, 91, 10], ⟨15, true, (63503/200000)⟩⟩, ⟨.polynomial 46, [10, 88, 80], ⟨123, true, (177559/500000)⟩⟩, ⟨.polynomial 47, [90, 8, 16], ⟨246, true, (205387/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (205387/500000)⟩, ⟨123, true, (177559/500000)⟩, ⟨15, true, (63503/200000)⟩, ⟨49, true, (409449/1000000)⟩, ⟨14, true, (192057/500000)⟩, ⟨34, true, (362269/1000000)⟩, ⟨124, true, (361167/500000)⟩, ⟨167, true, (114627/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨246, true, (205387/500000)⟩, ⟨123, true, (177559/500000)⟩, ⟨15, true, (63503/200000)⟩, ⟨49, true, (409449/1000000)⟩, ⟨14, true, (192057/500000)⟩, ⟨34, true, (362269/1000000)⟩, ⟨124, true, (361167/500000)⟩, ⟨279, true, (233649/1000000)⟩, ⟨268, true, (20707/125000)⟩, ⟨156, true, (26303/200000)⟩, ⟨469, true, (189197/1000000)⟩, ⟨246, false, (153001/250000)⟩, ⟨467, true, (100857/1000000)⟩, ⟨157, true, (7619/40000)⟩, ⟨479, true, (108363/1000000)⟩, ⟨147, true, (3719/25000)⟩, ⟨248, true, (114353/1000000)⟩, ⟨245, true, (162569/500000)⟩, ⟨59, true, (168553/500000)⟩, ⟨24, true, (200619/500000)⟩, ⟨256, true, (184701/1000000)⟩, ⟨137, true, (40521/200000)⟩, ⟨234, true, (124011/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 16, 17, 19, 20, 21, 22, 27, 29, 34, 39, 40, 50, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 62, [57, 7, 14], ⟨249, true, (108753/250000)⟩⟩, ⟨.polynomial 48, [21, 57, 10], ⟨125, true, (6394/15625)⟩⟩, ⟨.polynomial 49, [58, 10, 44], ⟨128, true, (43957/125000)⟩⟩, ⟨.polynomial 63, [55, 24, 18], ⟨134, true, (88873/200000)⟩⟩, ⟨.polynomial 50, [16, 48, 45], ⟨468, true, (286857/1000000)⟩⟩, ⟨.polynomial 51, [27, 61, 6, 5, 36], ⟨236, true, (89793/500000)⟩⟩, ⟨.polynomial 4, [7, 22, 64, 12, 34], ⟨234, true, (32209/250000)⟩⟩, ⟨.polynomial 52, [0, 62, 8, 6, 38], ⟨239, true, (108629/500000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (108629/500000)⟩, ⟨234, true, (32209/250000)⟩, ⟨236, true, (89793/500000)⟩, ⟨468, true, (286857/1000000)⟩, ⟨134, true, (88873/200000)⟩, ⟨128, true, (43957/125000)⟩, ⟨125, true, (6394/15625)⟩, ⟨249, true, (108753/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 53, [8, 5, 24, 64, 39], ⟨268, true, (88469/500000)⟩⟩, ⟨.polynomial 5, [14, 58, 73, 61, 36], ⟨37, true, (88183/500000)⟩⟩, ⟨.polynomial 6, [3, 60, 11, 63, 36], ⟨235, true, (38179/200000)⟩⟩, ⟨.polynomial 54, [15, 68, 74, 17, 51], ⟨147, true, (149129/1000000)⟩⟩, ⟨.polynomial 55, [75, 11, 15, 69, 52], ⟨479, true, (56909/500000)⟩⟩, ⟨.polynomial 56, [77, 60, 15, 66, 36], ⟨45, true, (106799/500000)⟩⟩, ⟨.polynomial 9, [20, 62, 70, 10, 47], ⟨146, true, (164401/1000000)⟩⟩, ⟨.polynomial 10, [13, 63, 71, 65, 48], ⟨156, true, (132299/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (132299/1000000)⟩, ⟨146, true, (164401/1000000)⟩, ⟨45, true, (106799/500000)⟩, ⟨479, true, (56909/500000)⟩, ⟨147, true, (149129/1000000)⟩, ⟨235, true, (38179/200000)⟩, ⟨37, true, (88183/500000)⟩, ⟨268, true, (88469/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [17, 59, 71, 66, 45], ⟨139, true, (43083/200000)⟩⟩, ⟨.polynomial 12, [23, 60, 72, 64, 46], ⟨149, true, (12109/100000)⟩⟩, ⟨.polynomial 57, [83, 63, 36, 17, 54], ⟨259, true, (20563/100000)⟩⟩, ⟨.polynomial 14, [36, 79, 66, 85, 25, 80, 48], ⟨46, true, (129747/1000000)⟩⟩, ⟨.polynomial 64, [70, 20, 4, 13, 68, 37, 51], ⟨356, true, (151089/500000)⟩⟩, ⟨.polynomial 58, [71, 78, 34, 14, 70, 27, 53], ⟨137, true, (204313/1000000)⟩⟩, ⟨.polynomial 65, [86, 78, 1, 89, 83, 23, 51], ⟨36, true, (131519/1000000)⟩⟩, ⟨.polynomial 66, [3, 20, 18, 90, 85, 79, 54], ⟨68, true, (22419/200000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (22419/200000)⟩, ⟨36, true, (131519/1000000)⟩, ⟨137, true, (204313/1000000)⟩, ⟨356, true, (151089/500000)⟩, ⟨46, true, (129747/1000000)⟩, ⟨259, true, (20563/100000)⟩, ⟨149, true, (12109/100000)⟩, ⟨139, true, (43083/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 59, [10, 78, 69, 90, 42, 24, 60], ⟨256, true, (99477/500000)⟩⟩, ⟨.polynomial 16, [44, 74, 82, 89, 88, 14, 52], ⟨27, true, (110909/500000)⟩⟩, ⟨.polynomial 17, [87, 9, 85, 76, 44, 74, 64], ⟨569, true, (152493/1000000)⟩⟩, ⟨.polynomial 18, [72, 17, 45, 79, 30, 76, 64], ⟨379, true, (124393/1000000)⟩⟩, ⟨.polynomial 22, [21, 41, 34, 77, 29, 74, 54], ⟨257, true, (1779/12500)⟩⟩, ⟨.polynomial 24, [3, 92, 86], ⟨24, true, (203909/500000)⟩⟩, ⟨.polynomial 26, [10, 90, 15], ⟨14, true, (96787/250000)⟩⟩, ⟨.polynomial 27, [11, 90, 41], ⟨49, true, (51493/125000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (51493/125000)⟩, ⟨14, true, (96787/250000)⟩, ⟨24, true, (203909/500000)⟩, ⟨257, true, (1779/12500)⟩, ⟨379, true, (124393/1000000)⟩, ⟨569, true, (152493/1000000)⟩, ⟨27, true, (110909/500000)⟩, ⟨256, true, (99477/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [93, 92, 16], ⟨15, true, (318299/1000000)⟩⟩, ⟨.polynomial 29, [94, 92, 6], ⟨59, true, (338493/1000000)⟩⟩, ⟨.polynomial 30, [28, 90, 82], ⟨123, true, (182793/500000)⟩⟩, ⟨.polynomial 31, [92, 6, 81], ⟨245, true, (1026/3125)⟩⟩, ⟨.polynomial 67, [93, 43, 23], ⟨249, true, (440467/1000000)⟩⟩, ⟨.polynomial 33, [12, 93, 21], ⟨125, true, (424253/1000000)⟩⟩, ⟨.polynomial 34, [94, 29, 80], ⟨128, true, (181469/500000)⟩⟩, ⟨.polynomial 60, [91, 17, 27], ⟨134, true, (223221/500000)⟩⟩]
def state19 : List Endpoint := [⟨134, true, (223221/500000)⟩, ⟨128, true, (181469/500000)⟩, ⟨125, true, (424253/1000000)⟩, ⟨249, true, (440467/1000000)⟩, ⟨245, true, (1026/3125)⟩, ⟨123, true, (182793/500000)⟩, ⟨59, true, (338493/1000000)⟩, ⟨15, true, (318299/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨134, true, (223221/500000)⟩, ⟨128, true, (181469/500000)⟩, ⟨125, true, (424253/1000000)⟩, ⟨249, true, (440467/1000000)⟩, ⟨245, true, (1026/3125)⟩, ⟨123, true, (182793/500000)⟩, ⟨59, true, (338493/1000000)⟩, ⟨15, true, (318299/1000000)⟩, ⟨49, true, (51493/125000)⟩, ⟨14, true, (96787/250000)⟩, ⟨24, true, (203909/500000)⟩, ⟨379, true, (124393/1000000)⟩, ⟨27, true, (110909/500000)⟩, ⟨256, true, (99477/500000)⟩, ⟨68, true, (22419/200000)⟩, ⟨36, true, (131519/1000000)⟩, ⟨137, true, (204313/1000000)⟩, ⟨46, true, (129747/1000000)⟩, ⟨259, true, (20563/100000)⟩, ⟨149, true, (12109/100000)⟩, ⟨156, true, (132299/1000000)⟩, ⟨479, true, (56909/500000)⟩, ⟨37, true, (88183/500000)⟩, ⟨239, true, (108629/500000)⟩, ⟨234, true, (32209/250000)⟩, ⟨236, true, (89793/500000)⟩, ⟨468, true, (286857/1000000)⟩, ⟨246, true, (205387/500000)⟩, ⟨124, true, (361167/500000)⟩, ⟨246, false, (153001/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 30, 32, 33, 34, 35, 40, 46, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [59, 11, 21], ⟨349, true, (331211/1000000)⟩⟩, ⟨.polynomial 38, [27, 30], ⟨248, true, (57623/500000)⟩⟩, ⟨.polynomial 68, [9], ⟨13, true, (318299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [50, 67, 72, 15, 12, 31], ⟨147, true, (74769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [51, 68, 73, 16, 12, 7], ⟨479, true, (11489/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 64, 74, 27, 12, 62, 59], ⟨157, true, (19119/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [48, 26, 73, 74, 75, 59, 2], ⟨467, true, (50483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [47, 62, 70, 32, 31, 45], ⟨246, false, (152831/250000)⟩⟩]
def state20 : List Endpoint := [⟨246, false, (152831/250000)⟩, ⟨467, true, (50483/500000)⟩, ⟨157, true, (19119/100000)⟩, ⟨479, true, (11489/100000)⟩, ⟨147, true, (74769/500000)⟩, ⟨13, true, (318299/1000000)⟩, ⟨248, true, (57623/500000)⟩, ⟨349, true, (331211/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [48, 63, 71, 33, 36, 8], ⟨146, true, (164693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 64, 72, 34, 12, 8, 28], ⟨469, true, (97851/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [50, 65, 73, 35, 12, 67], ⟨156, true, (67209/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [49, 2, 74, 38, 35, 16], ⟨236, true, (46251/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [50, 3, 75, 39, 10, 13], ⟨268, true, (182321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [47, 66, 69, 72, 10, 22, 20], ⟨17, true, (41489/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [48, 67, 70, 73, 29, 31, 82], ⟨67, true, (53941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 68, 71, 74, 3, 42, 28], ⟨267, true, (58101/250000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (58101/250000)⟩, ⟨67, true, (53941/500000)⟩, ⟨17, true, (41489/125000)⟩, ⟨268, true, (182321/1000000)⟩, ⟨236, true, (46251/250000)⟩, ⟨156, true, (67209/500000)⟩, ⟨469, true, (97851/500000)⟩, ⟨146, true, (164693/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 69, 72, 75, 39, 19, 34], ⟨279, true, (63591/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 70, 73, 76, 72, 8, 6], ⟨167, true, (23073/200000)⟩⟩, ⟨.polynomial 41, [11, 0], ⟨124, true, (723181/1000000)⟩⟩, ⟨.polynomial 61, [36, 86, 10], ⟨14, true, (4843/12500)⟩⟩, ⟨.polynomial 43, [37, 86, 10], ⟨49, true, (418449/1000000)⟩⟩, ⟨.polynomial 44, [89, 88, 10], ⟨15, true, (160209/500000)⟩⟩, ⟨.polynomial 46, [10, 85, 77], ⟨123, true, (92751/250000)⟩⟩, ⟨.polynomial 47, [87, 7, 16], ⟨246, true, (42637/100000)⟩⟩]
def state22 : List Endpoint := [⟨246, true, (42637/100000)⟩, ⟨123, true, (92751/250000)⟩, ⟨15, true, (160209/500000)⟩, ⟨49, true, (418449/1000000)⟩, ⟨14, true, (4843/12500)⟩, ⟨124, true, (723181/1000000)⟩, ⟨167, true, (23073/200000)⟩, ⟨279, true, (63591/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [88, 7, 19], ⟨249, true, (231127/500000)⟩⟩, ⟨.polynomial 48, [38, 88, 14], ⟨125, true, (106593/250000)⟩⟩, ⟨.polynomial 49, [89, 13, 75], ⟨128, true, (368321/1000000)⟩⟩, ⟨.polynomial 63, [86, 43, 23], ⟨134, true, (446851/1000000)⟩⟩, ⟨.polynomial 50, [21, 79, 76], ⟨468, true, (143483/500000)⟩⟩, ⟨.polynomial 69, [53, 3, 6, 33, 67], ⟨235, true, (50411/250000)⟩⟩, ⟨.polynomial 51, [54, 93, 7, 6, 68], ⟨236, true, (6067/31250)⟩⟩, ⟨.polynomial 4, [8, 29, 96, 12, 66], ⟨234, true, (65749/500000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (65749/500000)⟩, ⟨236, true, (6067/31250)⟩, ⟨235, true, (50411/250000)⟩, ⟨468, true, (143483/500000)⟩, ⟨134, true, (446851/1000000)⟩, ⟨128, true, (368321/1000000)⟩, ⟨125, true, (106593/250000)⟩, ⟨249, true, (231127/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨234, true, (65749/500000)⟩, ⟨236, true, (6067/31250)⟩, ⟨235, true, (50411/250000)⟩, ⟨468, true, (143483/500000)⟩, ⟨134, true, (446851/1000000)⟩, ⟨128, true, (368321/1000000)⟩, ⟨125, true, (106593/250000)⟩, ⟨249, true, (231127/500000)⟩, ⟨246, true, (42637/100000)⟩, ⟨123, true, (92751/250000)⟩, ⟨15, true, (160209/500000)⟩, ⟨49, true, (418449/1000000)⟩, ⟨14, true, (4843/12500)⟩, ⟨124, true, (723181/1000000)⟩, ⟨279, true, (63591/250000)⟩, ⟨67, true, (53941/500000)⟩, ⟨17, true, (41489/125000)⟩, ⟨469, true, (97851/500000)⟩, ⟨246, false, (152831/250000)⟩, ⟨157, true, (19119/100000)⟩, ⟨13, true, (318299/1000000)⟩, ⟨248, true, (57623/500000)⟩, ⟨245, true, (1026/3125)⟩, ⟨59, true, (338493/1000000)⟩, ⟨24, true, (203909/500000)⟩, ⟨68, true, (22419/200000)⟩, ⟨137, true, (204313/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 22, 24, 26, 29, 30, 36, 38, 42, 46, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [0, 58, 9, 7, 35], ⟨239, true, (237521/1000000)⟩⟩, ⟨.polynomial 53, [9, 6, 22, 60, 36], ⟨268, true, (191397/1000000)⟩⟩, ⟨.polynomial 54, [14, 62, 67, 15, 45], ⟨147, true, (37423/250000)⟩⟩, ⟨.polynomial 55, [68, 10, 14, 63, 46], ⟨479, true, (118703/1000000)⟩⟩, ⟨.polynomial 56, [70, 54, 14, 60, 31], ⟨45, true, (214721/1000000)⟩⟩, ⟨.polynomial 9, [18, 56, 64, 9, 42], ⟨146, true, (16487/100000)⟩⟩, ⟨.polynomial 10, [12, 57, 65, 59, 43], ⟨156, true, (134717/1000000)⟩⟩, ⟨.polynomial 11, [16, 53, 65, 60, 40], ⟨139, true, (8687/40000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (8687/40000)⟩, ⟨156, true, (134717/1000000)⟩, ⟨146, true, (16487/100000)⟩, ⟨45, true, (214721/1000000)⟩, ⟨479, true, (118703/1000000)⟩, ⟨147, true, (37423/250000)⟩, ⟨268, true, (191397/1000000)⟩, ⟨239, true, (237521/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [21, 54, 66, 58, 41], ⟨149, true, (3787/31250)⟩⟩, ⟨.polynomial 57, [76, 57, 32, 16, 49], ⟨259, true, (27167/125000)⟩⟩, ⟨.polynomial 14, [32, 73, 60, 78, 23, 74, 43], ⟨46, true, (130193/1000000)⟩⟩, ⟨.polynomial 70, [31, 71, 37, 35, 27, 11, 46], ⟨37, true, (22329/125000)⟩⟩, ⟨.polynomial 71, [27, 33, 56, 36, 37, 72, 30], ⟨78, true, (99431/1000000)⟩⟩, ⟨.polynomial 58, [66, 73, 32, 13, 65, 26, 49], ⟨137, true, (205299/1000000)⟩⟩, ⟨.polynomial 59, [9, 71, 62, 82, 37, 22, 54], ⟨256, true, (103023/500000)⟩⟩, ⟨.polynomial 16, [39, 67, 75, 81, 80, 17, 46], ⟨27, true, (45049/200000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (45049/200000)⟩, ⟨256, true, (103023/500000)⟩, ⟨137, true, (205299/1000000)⟩, ⟨78, true, (99431/1000000)⟩, ⟨37, true, (22329/125000)⟩, ⟨46, true, (130193/1000000)⟩, ⟨259, true, (27167/125000)⟩, ⟨149, true, (3787/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [80, 8, 78, 69, 39, 67, 58], ⟨569, true, (19117/125000)⟩⟩, ⟨.polynomial 18, [65, 5, 40, 72, 28, 69, 58], ⟨379, true, (126099/1000000)⟩⟩, ⟨.polynomial 22, [18, 37, 31, 70, 27, 67, 48], ⟨257, true, (144781/1000000)⟩⟩, ⟨.polynomial 24, [3, 84, 79], ⟨24, true, (82249/200000)⟩⟩, ⟨.polynomial 26, [9, 83, 14], ⟨14, true, (388063/1000000)⟩⟩, ⟨.polynomial 27, [10, 83, 38], ⟨49, true, (83779/200000)⟩⟩, ⟨.polynomial 72, [87, 9, 69], ⟨48, true, (285431/1000000)⟩⟩, ⟨.polynomial 28, [87, 86, 16], ⟨15, true, (320717/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (320717/1000000)⟩, ⟨48, true, (285431/1000000)⟩, ⟨49, true, (83779/200000)⟩, ⟨14, true, (388063/1000000)⟩, ⟨24, true, (82249/200000)⟩, ⟨257, true, (144781/1000000)⟩, ⟨379, true, (126099/1000000)⟩, ⟨569, true, (19117/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [88, 86, 7], ⟨59, true, (42367/125000)⟩⟩, ⟨.polynomial 30, [26, 84, 76], ⟨123, true, (23759/62500)⟩⟩, ⟨.polynomial 31, [86, 7, 75], ⟨245, true, (330781/1000000)⟩⟩, ⟨.polynomial 67, [87, 41, 23], ⟨249, true, (466067/1000000)⟩⟩, ⟨.polynomial 33, [13, 87, 21], ⟨125, true, (433763/1000000)⟩⟩, ⟨.polynomial 34, [88, 27, 74], ⟨128, true, (377397/1000000)⟩⟩, ⟨.polynomial 60, [85, 16, 27], ⟨134, true, (447991/1000000)⟩⟩, ⟨.polynomial 35, [86, 13, 27], ⟨349, true, (168901/500000)⟩⟩]
def state27 : List Endpoint := [⟨349, true, (168901/500000)⟩, ⟨134, true, (447991/1000000)⟩, ⟨128, true, (377397/1000000)⟩, ⟨125, true, (433763/1000000)⟩, ⟨249, true, (466067/1000000)⟩, ⟨245, true, (330781/1000000)⟩, ⟨123, true, (23759/62500)⟩, ⟨59, true, (42367/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨349, true, (168901/500000)⟩, ⟨134, true, (447991/1000000)⟩, ⟨128, true, (377397/1000000)⟩, ⟨125, true, (433763/1000000)⟩, ⟨249, true, (466067/1000000)⟩, ⟨245, true, (330781/1000000)⟩, ⟨123, true, (23759/62500)⟩, ⟨59, true, (42367/125000)⟩, ⟨15, true, (320717/1000000)⟩, ⟨48, true, (285431/1000000)⟩, ⟨49, true, (83779/200000)⟩, ⟨14, true, (388063/1000000)⟩, ⟨24, true, (82249/200000)⟩, ⟨27, true, (45049/200000)⟩, ⟨256, true, (103023/500000)⟩, ⟨137, true, (205299/1000000)⟩, ⟨46, true, (130193/1000000)⟩, ⟨259, true, (27167/125000)⟩, ⟨149, true, (3787/31250)⟩, ⟨156, true, (134717/1000000)⟩, ⟨239, true, (237521/1000000)⟩, ⟨234, true, (65749/500000)⟩, ⟨236, true, (6067/31250)⟩, ⟨468, true, (143483/500000)⟩, ⟨246, true, (42637/100000)⟩, ⟨124, true, (723181/1000000)⟩, ⟨246, false, (152831/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 21, 22, 23, 25, 31, 32, 33, 35, 40, 45, 50, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [23, 26], ⟨248, true, (2887/25000)⟩⟩, ⟨.polynomial 68, [9], ⟨13, true, (320717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [45, 62, 67, 15, 13, 27], ⟨147, true, (9361/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [46, 63, 68, 16, 13, 7], ⟨479, true, (119277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [47, 64, 69, 17, 12, 7, 54], ⟨157, true, (191903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [44, 24, 68, 69, 70, 54, 2], ⟨467, true, (101/1000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [43, 57, 65, 28, 27, 41], ⟨246, false, (610949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [44, 58, 66, 29, 32, 8], ⟨146, true, (165031/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (165031/1000000)⟩, ⟨246, false, (610949/1000000)⟩, ⟨467, true, (101/1000)⟩, ⟨157, true, (191903/1000000)⟩, ⟨479, true, (119277/1000000)⟩, ⟨147, true, (9361/62500)⟩, ⟨13, true, (320717/1000000)⟩, ⟨248, true, (2887/25000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 59, 67, 30, 12, 8, 26], ⟨469, true, (40061/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [46, 60, 68, 31, 12, 62], ⟨156, true, (67879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [45, 2, 69, 34, 31, 16], ⟨236, true, (198873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [46, 3, 70, 35, 10, 13], ⟨268, true, (195837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [43, 61, 64, 67, 10, 23, 20], ⟨17, true, (334033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 62, 65, 68, 2, 37, 27], ⟨267, true, (9811/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 63, 66, 69, 34, 18, 31], ⟨279, true, (270509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [46, 64, 67, 70, 66, 7, 5], ⟨167, true, (115697/1000000)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (115697/1000000)⟩, ⟨279, true, (270509/1000000)⟩, ⟨267, true, (9811/40000)⟩, ⟨17, true, (334033/1000000)⟩, ⟨268, true, (195837/1000000)⟩, ⟨236, true, (198873/1000000)⟩, ⟨156, true, (67879/500000)⟩, ⟨469, true, (40061/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [10, 0], ⟨124, true, (723547/1000000)⟩⟩, ⟨.polynomial 61, [33, 80, 9], ⟨14, true, (6066/15625)⟩⟩, ⟨.polynomial 43, [34, 80, 9], ⟨49, true, (211749/500000)⟩⟩, ⟨.polynomial 44, [83, 82, 9], ⟨15, true, (160879/500000)⟩⟩, ⟨.polynomial 46, [9, 79, 71], ⟨123, true, (384873/1000000)⟩⟩, ⟨.polynomial 47, [81, 7, 15], ⟨246, true, (17571/40000)⟩⟩, ⟨.polynomial 62, [82, 7, 18], ⟨249, true, (241393/500000)⟩⟩, ⟨.polynomial 48, [37, 82, 13], ⟨125, true, (108701/250000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (108701/250000)⟩, ⟨249, true, (241393/500000)⟩, ⟨246, true, (17571/40000)⟩, ⟨123, true, (384873/1000000)⟩, ⟨15, true, (160879/500000)⟩, ⟨49, true, (211749/500000)⟩, ⟨14, true, (6066/15625)⟩, ⟨124, true, (723547/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [83, 12, 69], ⟨128, true, (381837/1000000)⟩⟩, ⟨.polynomial 63, [80, 40, 22], ⟨134, true, (17923/40000)⟩⟩, ⟨.polynomial 50, [20, 73, 70], ⟨468, true, (287/1000)⟩⟩, ⟨.polynomial 69, [48, 3, 6, 32, 62], ⟨235, true, (2631/12500)⟩⟩, ⟨.polynomial 51, [49, 87, 7, 6, 63], ⟨236, true, (5171/25000)⟩⟩, ⟨.polynomial 4, [8, 28, 90, 12, 61], ⟨234, true, (133557/1000000)⟩⟩, ⟨.polynomial 52, [0, 88, 9, 7, 65], ⟨239, true, (127253/500000)⟩⟩, ⟨.polynomial 53, [9, 6, 30, 90, 66], ⟨268, true, (203619/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (203619/1000000)⟩, ⟨239, true, (127253/500000)⟩, ⟨234, true, (133557/1000000)⟩, ⟨236, true, (5171/25000)⟩, ⟨235, true, (2631/12500)⟩, ⟨468, true, (287/1000)⟩, ⟨134, true, (17923/40000)⟩, ⟨128, true, (381837/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [14, 92, 97, 15, 75], ⟨147, true, (149847/1000000)⟩⟩, ⟨.polynomial 55, [98, 10, 14, 93, 76], ⟨479, true, (122151/1000000)⟩⟩, ⟨.polynomial 56, [100, 84, 14, 90, 61], ⟨45, true, (215239/1000000)⟩⟩, ⟨.polynomial 9, [18, 86, 94, 9, 72], ⟨146, true, (82547/500000)⟩⟩, ⟨.polynomial 10, [12, 87, 95, 89, 73], ⟨156, true, (27181/200000)⟩⟩, ⟨.polynomial 11, [16, 83, 95, 90, 70], ⟨139, true, (218711/1000000)⟩⟩, ⟨.polynomial 12, [21, 84, 96, 88, 71], ⟨149, true, (4849/40000)⟩⟩, ⟨.polynomial 73, [55, 96, 101, 17, 68], ⟨26, true, (46703/500000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (46703/500000)⟩, ⟨149, true, (4849/40000)⟩, ⟨139, true, (218711/1000000)⟩, ⟨156, true, (27181/200000)⟩, ⟨146, true, (82547/500000)⟩, ⟨45, true, (215239/1000000)⟩, ⟨479, true, (122151/1000000)⟩, ⟨147, true, (149847/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨26, true, (46703/500000)⟩, ⟨149, true, (4849/40000)⟩, ⟨139, true, (218711/1000000)⟩, ⟨156, true, (27181/200000)⟩, ⟨146, true, (82547/500000)⟩, ⟨45, true, (215239/1000000)⟩, ⟨479, true, (122151/1000000)⟩, ⟨147, true, (149847/1000000)⟩, ⟨268, true, (203619/1000000)⟩, ⟨239, true, (127253/500000)⟩, ⟨234, true, (133557/1000000)⟩, ⟨236, true, (5171/25000)⟩, ⟨235, true, (2631/12500)⟩, ⟨468, true, (287/1000)⟩, ⟨128, true, (381837/1000000)⟩, ⟨249, true, (241393/500000)⟩, ⟨246, true, (17571/40000)⟩, ⟨123, true, (384873/1000000)⟩, ⟨49, true, (211749/500000)⟩, ⟨124, true, (723547/1000000)⟩, ⟨279, true, (270509/1000000)⟩, ⟨17, true, (334033/1000000)⟩, ⟨469, true, (40061/200000)⟩, ⟨246, false, (610949/1000000)⟩, ⟨157, true, (191903/1000000)⟩, ⟨13, true, (320717/1000000)⟩, ⟨245, true, (330781/1000000)⟩, ⟨59, true, (42367/125000)⟩, ⟨48, true, (285431/1000000)⟩, ⟨24, true, (82249/200000)⟩, ⟨137, true, (205299/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 27, 31, 33, 35, 38, 45, 47, 49, 52, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [71, 52, 27, 15, 44], ⟨259, true, (225871/1000000)⟩⟩, ⟨.polynomial 14, [27, 68, 55, 1, 20, 69, 38], ⟨46, true, (65283/500000)⟩⟩, ⟨.polynomial 70, [27, 66, 32, 31, 23, 12, 41], ⟨37, true, (181253/1000000)⟩⟩, ⟨.polynomial 64, [60, 19, 6, 13, 58, 29, 42], ⟨356, true, (160631/500000)⟩⟩, ⟨.polynomial 58, [61, 68, 28, 14, 60, 23, 44], ⟨137, true, (25757/125000)⟩⟩, ⟨.polynomial 65, [75, 68, 1, 77, 73, 22, 42], ⟨36, true, (13693/100000)⟩⟩, ⟨.polynomial 66, [4, 20, 19, 78, 34, 69, 45], ⟨68, true, (117617/1000000)⟩⟩, ⟨.polynomial 59, [12, 68, 59, 7, 34, 23, 51], ⟨256, true, (42317/200000)⟩⟩]
def state33 : List Endpoint := [⟨256, true, (42317/200000)⟩, ⟨68, true, (117617/1000000)⟩, ⟨36, true, (13693/100000)⟩, ⟨137, true, (25757/125000)⟩, ⟨356, true, (160631/500000)⟩, ⟨37, true, (181253/1000000)⟩, ⟨46, true, (65283/500000)⟩, ⟨259, true, (225871/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 16, [37, 64, 72, 78, 77, 20, 43], ⟨27, true, (22767/100000)⟩⟩, ⟨.polynomial 17, [77, 11, 75, 66, 36, 64, 55], ⟨569, true, (30643/200000)⟩⟩, ⟨.polynomial 18, [62, 7, 37, 69, 28, 66, 55], ⟨379, true, (15899/125000)⟩⟩, ⟨.polynomial 22, [21, 35, 30, 67, 28, 64, 45], ⟨257, true, (146849/1000000)⟩⟩, ⟨.polynomial 24, [3, 81, 76], ⟨24, true, (41367/100000)⟩⟩, ⟨.polynomial 74, [13, 79, 74], ⟨29, true, (139703/500000)⟩⟩, ⟨.polynomial 75, [8, 81, 69], ⟨13, true, (32293/100000)⟩⟩, ⟨.polynomial 26, [13, 82, 19], ⟨14, true, (19433/50000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (19433/50000)⟩, ⟨13, true, (32293/100000)⟩, ⟨29, true, (139703/500000)⟩, ⟨24, true, (41367/100000)⟩, ⟨257, true, (146849/1000000)⟩, ⟨379, true, (15899/125000)⟩, ⟨569, true, (30643/200000)⟩, ⟨27, true, (22767/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [14, 82, 38], ⟨49, true, (423871/1000000)⟩⟩, ⟨.polynomial 28, [85, 84, 20], ⟨15, true, (64381/200000)⟩⟩, ⟨.polynomial 29, [86, 84, 8], ⟨59, true, (67843/200000)⟩⟩, ⟨.polynomial 30, [30, 82, 74], ⟨123, true, (9821/25000)⟩⟩, ⟨.polynomial 31, [84, 8, 73], ⟨245, true, (332849/1000000)⟩⟩, ⟨.polynomial 67, [85, 41, 27], ⟨249, true, (24283/50000)⟩⟩, ⟨.polynomial 33, [14, 85, 25], ⟨125, true, (44049/100000)⟩⟩, ⟨.polynomial 34, [86, 31, 72], ⟨128, true, (389619/1000000)⟩⟩]
def state35 : List Endpoint := [⟨128, true, (389619/1000000)⟩, ⟨125, true, (44049/100000)⟩, ⟨249, true, (24283/50000)⟩, ⟨245, true, (332849/1000000)⟩, ⟨123, true, (9821/25000)⟩, ⟨59, true, (67843/200000)⟩, ⟨15, true, (64381/200000)⟩, ⟨49, true, (423871/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [83, 19, 31], ⟨134, true, (448903/1000000)⟩⟩, ⟨.polynomial 35, [84, 14, 31], ⟨349, true, (342343/1000000)⟩⟩, ⟨.polynomial 38, [39, 49], ⟨248, true, (115599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 91, 96, 18, 11, 46], ⟨147, true, (74953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [75, 92, 97, 19, 11, 6], ⟨479, true, (30647/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [76, 93, 98, 20, 11, 6, 83], ⟨157, true, (19297/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [73, 33, 97, 98, 99, 83, 2], ⟨467, true, (50509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [72, 86, 94, 42, 41, 70], ⟨246, false, (610659/1000000)⟩⟩]
def state36 : List Endpoint := [⟨246, false, (610659/1000000)⟩, ⟨467, true, (50509/500000)⟩, ⟨157, true, (19297/100000)⟩, ⟨479, true, (30647/250000)⟩, ⟨147, true, (74953/500000)⟩, ⟨248, true, (115599/1000000)⟩, ⟨349, true, (342343/1000000)⟩, ⟨134, true, (448903/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨246, false, (610659/1000000)⟩, ⟨467, true, (50509/500000)⟩, ⟨157, true, (19297/100000)⟩, ⟨479, true, (30647/250000)⟩, ⟨147, true, (74953/500000)⟩, ⟨248, true, (115599/1000000)⟩, ⟨349, true, (342343/1000000)⟩, ⟨134, true, (448903/1000000)⟩, ⟨128, true, (389619/1000000)⟩, ⟨125, true, (44049/100000)⟩, ⟨249, true, (24283/50000)⟩, ⟨245, true, (332849/1000000)⟩, ⟨123, true, (9821/25000)⟩, ⟨59, true, (67843/200000)⟩, ⟨15, true, (64381/200000)⟩, ⟨14, true, (19433/50000)⟩, ⟨13, true, (32293/100000)⟩, ⟨29, true, (139703/500000)⟩, ⟨24, true, (41367/100000)⟩, ⟨256, true, (42317/200000)⟩, ⟨68, true, (117617/1000000)⟩, ⟨36, true, (13693/100000)⟩, ⟨137, true, (25757/125000)⟩, ⟨46, true, (65283/500000)⟩, ⟨259, true, (225871/1000000)⟩, ⟨149, true, (4849/40000)⟩, ⟨239, true, (127253/500000)⟩, ⟨234, true, (133557/1000000)⟩, ⟨236, true, (5171/25000)⟩, ⟨246, true, (17571/40000)⟩, ⟨124, true, (723547/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 24, 25, 26, 27, 30, 31, 33, 41, 42, 43, 48, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [41, 55, 63, 28, 30, 7], ⟨146, true, (165211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 56, 64, 29, 11, 7, 26], ⟨469, true, (25467/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [43, 57, 65, 30, 11, 59], ⟨156, true, (68353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [42, 2, 66, 32, 30, 15], ⟨236, true, (211051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [43, 3, 67, 33, 9, 12], ⟨268, true, (51883/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [40, 58, 61, 64, 21, 20, 19], ⟨17, true, (335307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [41, 59, 62, 65, 27, 29, 74], ⟨67, true, (54557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [42, 60, 63, 66, 19, 37, 16], ⟨127, true, (233827/500000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (233827/500000)⟩, ⟨67, true, (54557/500000)⟩, ⟨17, true, (335307/1000000)⟩, ⟨268, true, (51883/250000)⟩, ⟨236, true, (211051/1000000)⟩, ⟨156, true, (68353/500000)⟩, ⟨469, true, (25467/125000)⟩, ⟨146, true, (165211/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 61, 64, 67, 4, 37, 27], ⟨267, true, (64071/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 62, 65, 68, 35, 19, 33], ⟨279, true, (141451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [45, 63, 66, 69, 65, 9, 7], ⟨167, true, (1449/12500)⟩⟩, ⟨.polynomial 41, [12, 0], ⟨124, true, (180947/250000)⟩⟩, ⟨.polynomial 61, [35, 79, 11], ⟨14, true, (388777/1000000)⟩⟩, ⟨.polynomial 43, [36, 79, 11], ⟨49, true, (213651/500000)⟩⟩, ⟨.polynomial 44, [82, 81, 11], ⟨15, true, (161353/500000)⟩⟩, ⟨.polynomial 46, [11, 78, 70], ⟨123, true, (397051/1000000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (397051/1000000)⟩, ⟨15, true, (161353/500000)⟩, ⟨49, true, (213651/500000)⟩, ⟨14, true, (388777/1000000)⟩, ⟨124, true, (180947/250000)⟩, ⟨167, true, (1449/12500)⟩, ⟨279, true, (141451/500000)⟩, ⟨267, true, (64071/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 76, [55, 80, 8], ⟨147, false, (315841/1000000)⟩⟩, ⟨.polynomial 47, [81, 8, 18], ⟨246, true, (225151/500000)⟩⟩, ⟨.polynomial 62, [82, 8, 21], ⟨249, true, (49849/100000)⟩⟩, ⟨.polynomial 48, [38, 82, 16], ⟨125, true, (441291/1000000)⟩⟩, ⟨.polynomial 49, [83, 15, 69], ⟨128, true, (98383/250000)⟩⟩, ⟨.polynomial 63, [80, 43, 25], ⟨134, true, (224481/500000)⟩⟩, ⟨.polynomial 50, [23, 73, 70], ⟨468, true, (143509/500000)⟩⟩, ⟨.polynomial 51, [50, 86, 7, 5, 62], ⟨236, true, (218157/1000000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (218157/1000000)⟩, ⟨468, true, (143509/500000)⟩, ⟨134, true, (224481/500000)⟩, ⟨128, true, (98383/250000)⟩, ⟨125, true, (441291/1000000)⟩, ⟨249, true, (49849/100000)⟩, ⟨246, true, (225151/500000)⟩, ⟨147, false, (315841/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 4, [8, 29, 89, 12, 60], ⟨234, true, (135321/1000000)⟩⟩, ⟨.polynomial 52, [0, 87, 9, 6, 64], ⟨239, true, (26889/100000)⟩⟩, ⟨.polynomial 53, [8, 5, 31, 89, 65], ⟨268, true, (53611/250000)⟩⟩, ⟨.polynomial 54, [14, 91, 96, 15, 74], ⟨147, true, (74977/500000)⟩⟩, ⟨.polynomial 55, [97, 9, 14, 92, 75], ⟨479, true, (6239/50000)⟩⟩, ⟨.polynomial 56, [99, 83, 14, 89, 60], ⟨45, true, (107803/500000)⟩⟩, ⟨.polynomial 9, [18, 85, 93, 8, 71], ⟨146, true, (165253/1000000)⟩⟩, ⟨.polynomial 10, [11, 86, 94, 88, 72], ⟨156, true, (136819/1000000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (136819/1000000)⟩, ⟨146, true, (165253/1000000)⟩, ⟨45, true, (107803/500000)⟩, ⟨479, true, (6239/50000)⟩, ⟨147, true, (74977/500000)⟩, ⟨268, true, (53611/250000)⟩, ⟨239, true, (26889/100000)⟩, ⟨234, true, (135321/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 11, [16, 82, 94, 89, 69], ⟨139, true, (220061/1000000)⟩⟩, ⟨.polynomial 12, [21, 83, 95, 87, 70], ⟨149, true, (30313/250000)⟩⟩, ⟨.polynomial 73, [57, 95, 100, 16, 67], ⟨26, true, (23819/250000)⟩⟩, ⟨.polynomial 77, [104, 27, 29, 99, 18], ⟨27, true, (236433/1000000)⟩⟩, ⟨.polynomial 57, [53, 88, 49, 17, 80], ⟨259, true, (232423/1000000)⟩⟩, ⟨.polynomial 14, [48, 104, 91, 2, 25, 105, 74], ⟨46, true, (131097/1000000)⟩⟩, ⟨.polynomial 70, [54, 102, 60, 56, 32, 13, 77], ⟨37, true, (91641/500000)⟩⟩, ⟨.polynomial 71, [32, 44, 87, 57, 59, 103, 39], ⟨78, true, (101567/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (101567/1000000)⟩, ⟨37, true, (91641/500000)⟩, ⟨46, true, (131097/1000000)⟩, ⟨259, true, (232423/1000000)⟩, ⟨27, true, (236433/1000000)⟩, ⟨26, true, (23819/250000)⟩, ⟨149, true, (30313/250000)⟩, ⟨139, true, (220061/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (101567/1000000)⟩, ⟨37, true, (91641/500000)⟩, ⟨46, true, (131097/1000000)⟩, ⟨259, true, (232423/1000000)⟩, ⟨27, true, (236433/1000000)⟩, ⟨26, true, (23819/250000)⟩, ⟨149, true, (30313/250000)⟩, ⟨139, true, (220061/1000000)⟩, ⟨156, true, (136819/1000000)⟩, ⟨146, true, (165253/1000000)⟩, ⟨45, true, (107803/500000)⟩, ⟨479, true, (6239/50000)⟩, ⟨147, true, (74977/500000)⟩, ⟨268, true, (53611/250000)⟩, ⟨239, true, (26889/100000)⟩, ⟨234, true, (135321/1000000)⟩, ⟨236, true, (218157/1000000)⟩, ⟨468, true, (143509/500000)⟩, ⟨246, true, (225151/500000)⟩, ⟨123, true, (397051/1000000)⟩, ⟨49, true, (213651/500000)⟩, ⟨124, true, (180947/250000)⟩, ⟨279, true, (141451/500000)⟩, ⟨469, true, (25467/125000)⟩, ⟨246, false, (610659/1000000)⟩, ⟨157, true, (19297/100000)⟩, ⟨245, true, (332849/1000000)⟩, ⟨59, true, (67843/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 24, 26, 28, 30, 38, 40, 42, 51, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [54, 18, 8, 15, 52, 26, 36], ⟨356, true, (4107/12500)⟩⟩, ⟨.polynomial 58, [55, 62, 26, 16, 54, 22, 38], ⟨137, true, (206789/1000000)⟩⟩, ⟨.polynomial 65, [69, 62, 1, 70, 67, 21, 36], ⟨36, true, (8693/62500)⟩⟩, ⟨.polynomial 59, [13, 61, 52, 8, 30, 21, 44], ⟨256, true, (54109/250000)⟩⟩, ⟨.polynomial 17, [69, 11, 67, 58, 31, 56, 47], ⟨569, true, (38361/250000)⟩⟩, ⟨.polynomial 18, [54, 6, 32, 61, 25, 58, 47], ⟨379, true, (8001/62500)⟩⟩, ⟨.polynomial 22, [21, 31, 27, 59, 25, 56, 37], ⟨257, true, (74359/500000)⟩⟩, ⟨.polynomial 24, [11, 73, 68], ⟨24, true, (422433/1000000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (422433/1000000)⟩, ⟨257, true, (74359/500000)⟩, ⟨379, true, (8001/62500)⟩, ⟨569, true, (38361/250000)⟩, ⟨256, true, (54109/250000)⟩, ⟨36, true, (8693/62500)⟩, ⟨137, true, (206789/1000000)⟩, ⟨356, true, (4107/12500)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [13, 71, 66], ⟨29, true, (70319/250000)⟩⟩, ⟨.polynomial 75, [6, 73, 61], ⟨13, true, (10159/31250)⟩⟩, ⟨.polynomial 26, [12, 74, 19], ⟨14, true, (7787/20000)⟩⟩, ⟨.polynomial 27, [13, 74, 34], ⟨49, true, (427833/1000000)⟩⟩, ⟨.polynomial 72, [78, 12, 60], ⟨48, true, (287567/1000000)⟩⟩, ⟨.polynomial 28, [78, 77, 21], ⟨15, true, (322819/1000000)⟩⟩, ⟨.polynomial 29, [79, 77, 9], ⟨59, true, (84861/250000)⟩⟩, ⟨.polynomial 30, [31, 75, 67], ⟨123, true, (404157/1000000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (404157/1000000)⟩, ⟨59, true, (84861/250000)⟩, ⟨15, true, (322819/1000000)⟩, ⟨48, true, (287567/1000000)⟩, ⟨49, true, (427833/1000000)⟩, ⟨14, true, (7787/20000)⟩, ⟨13, true, (10159/31250)⟩, ⟨29, true, (70319/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [77, 9, 66], ⟨245, true, (167359/500000)⟩⟩, ⟨.polynomial 67, [78, 39, 28], ⟨249, true, (250341/500000)⟩⟩, ⟨.polynomial 33, [14, 78, 26], ⟨125, true, (89251/200000)⟩⟩, ⟨.polynomial 34, [79, 32, 65], ⟨128, true, (100111/250000)⟩⟩, ⟨.polynomial 60, [76, 18, 32], ⟨134, true, (449743/1000000)⟩⟩, ⟨.polynomial 35, [77, 15, 32], ⟨349, true, (86449/250000)⟩⟩, ⟨.polynomial 38, [39, 46], ⟨248, true, (14461/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [67, 84, 89, 27, 12, 44], ⟨147, true, (150031/1000000)⟩⟩]
def state44 : List Endpoint := [⟨147, true, (150031/1000000)⟩, ⟨248, true, (14461/125000)⟩, ⟨349, true, (86449/250000)⟩, ⟨134, true, (449743/1000000)⟩, ⟨128, true, (100111/250000)⟩, ⟨125, true, (89251/200000)⟩, ⟨249, true, (250341/500000)⟩, ⟨245, true, (167359/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [68, 85, 90, 28, 12, 6], ⟨479, true, (125147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [69, 86, 91, 29, 11, 6, 76], ⟨157, true, (19387/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 34, 90, 91, 92, 76, 2], ⟨467, true, (25259/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [65, 79, 87, 43, 42, 63], ⟨246, false, (61041/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [66, 80, 88, 44, 49, 7], ⟨146, true, (165363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 81, 89, 45, 11, 7, 35], ⟨469, true, (103179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [68, 82, 90, 46, 11, 84], ⟨156, true, (137519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [67, 2, 91, 49, 46, 15], ⟨236, true, (44399/200000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (44399/200000)⟩, ⟨156, true, (137519/1000000)⟩, ⟨469, true, (103179/500000)⟩, ⟨146, true, (165363/1000000)⟩, ⟨246, false, (61041/100000)⟩, ⟨467, true, (25259/250000)⟩, ⟨157, true, (19387/100000)⟩, ⟨479, true, (125147/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [68, 3, 92, 50, 9, 12], ⟨268, true, (54501/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [65, 83, 86, 89, 23, 22, 19], ⟨17, true, (336423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [66, 84, 87, 90, 18, 55, 15], ⟨127, true, (475683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 85, 88, 91, 3, 53, 31], ⟨267, true, (131889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [68, 86, 89, 92, 50, 18, 39], ⟨279, true, (292677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [69, 87, 90, 93, 89, 8, 6], ⟨167, true, (116111/1000000)⟩⟩, ⟨.polynomial 41, [11, 0], ⟨124, true, (723997/1000000)⟩⟩, ⟨.polynomial 61, [41, 103, 10], ⟨14, true, (19473/50000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (19473/50000)⟩, ⟨124, true, (723997/1000000)⟩, ⟨167, true, (116111/1000000)⟩, ⟨279, true, (292677/1000000)⟩, ⟨267, true, (131889/500000)⟩, ⟨127, true, (475683/1000000)⟩, ⟨17, true, (336423/1000000)⟩, ⟨268, true, (54501/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨14, true, (19473/50000)⟩, ⟨124, true, (723997/1000000)⟩, ⟨279, true, (292677/1000000)⟩, ⟨267, true, (131889/500000)⟩, ⟨127, true, (475683/1000000)⟩, ⟨17, true, (336423/1000000)⟩, ⟨268, true, (54501/250000)⟩, ⟨236, true, (44399/200000)⟩, ⟨156, true, (137519/1000000)⟩, ⟨469, true, (103179/500000)⟩, ⟨246, false, (61041/100000)⟩, ⟨467, true, (25259/250000)⟩, ⟨157, true, (19387/100000)⟩, ⟨479, true, (125147/1000000)⟩, ⟨147, true, (150031/1000000)⟩, ⟨248, true, (14461/125000)⟩, ⟨245, true, (167359/500000)⟩, ⟨59, true, (84861/250000)⟩, ⟨48, true, (287567/1000000)⟩, ⟨13, true, (10159/31250)⟩, ⟨29, true, (70319/250000)⟩, ⟨24, true, (422433/1000000)⟩, ⟨256, true, (54109/250000)⟩, ⟨137, true, (206789/1000000)⟩, ⟨46, true, (131097/1000000)⟩, ⟨234, true, (135321/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 23, 25, 27, 30, 31, 32, 36, 38, 42, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [24, 61, 9], ⟨49, true, (86091/200000)⟩⟩, ⟨.polynomial 44, [64, 63, 9], ⟨15, true, (323519/1000000)⟩⟩, ⟨.polynomial 46, [9, 60, 52], ⟨123, true, (81599/200000)⟩⟩, ⟨.polynomial 76, [37, 62, 7], ⟨147, false, (76953/250000)⟩⟩, ⟨.polynomial 47, [63, 7, 15], ⟨246, true, (228907/500000)⟩⟩, ⟨.polynomial 62, [64, 7, 18], ⟨249, true, (63853/125000)⟩⟩, ⟨.polynomial 48, [28, 64, 14], ⟨125, true, (89391/200000)⟩⟩, ⟨.polynomial 49, [65, 13, 51], ⟨128, true, (101001/250000)⟩⟩]
def state47 : List Endpoint := [⟨128, true, (101001/250000)⟩, ⟨125, true, (89391/200000)⟩, ⟨249, true, (63853/125000)⟩, ⟨246, true, (228907/500000)⟩, ⟨147, false, (76953/250000)⟩, ⟨123, true, (81599/200000)⟩, ⟨15, true, (323519/1000000)⟩, ⟨49, true, (86091/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [62, 31, 22], ⟨134, true, (22491/50000)⟩⟩, ⟨.polynomial 50, [20, 55, 52], ⟨468, true, (71759/250000)⟩⟩, ⟨.polynomial 51, [35, 68, 7, 5, 44], ⟨236, true, (227463/1000000)⟩⟩, ⟨.polynomial 4, [8, 26, 71, 12, 42], ⟨234, true, (1369/10000)⟩⟩, ⟨.polynomial 52, [0, 69, 9, 6, 46], ⟨239, true, (140679/500000)⟩⟩, ⟨.polynomial 53, [8, 5, 28, 71, 47], ⟨268, true, (3489/15625)⟩⟩, ⟨.polynomial 54, [14, 73, 78, 15, 56], ⟨147, true, (75037/500000)⟩⟩, ⟨.polynomial 55, [79, 9, 14, 74, 57], ⟨479, true, (31717/250000)⟩⟩]
def state48 : List Endpoint := [⟨479, true, (31717/250000)⟩, ⟨147, true, (75037/500000)⟩, ⟨268, true, (3489/15625)⟩, ⟨239, true, (140679/500000)⟩, ⟨234, true, (1369/10000)⟩, ⟨236, true, (227463/1000000)⟩, ⟨468, true, (71759/250000)⟩, ⟨134, true, (22491/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [81, 65, 14, 71, 42], ⟨45, true, (215921/1000000)⟩⟩, ⟨.polynomial 9, [18, 67, 75, 8, 53], ⟨146, true, (41351/250000)⟩⟩, ⟨.polynomial 10, [11, 68, 76, 70, 54], ⟨156, true, (137617/1000000)⟩⟩, ⟨.polynomial 11, [16, 64, 76, 71, 51], ⟨139, true, (221273/1000000)⟩⟩, ⟨.polynomial 12, [21, 65, 77, 69, 52], ⟨149, true, (4851/40000)⟩⟩, ⟨.polynomial 73, [45, 77, 82, 16, 49], ⟨26, true, (19319/200000)⟩⟩, ⟨.polynomial 77, [86, 26, 27, 81, 18], ⟨27, true, (245363/1000000)⟩⟩, ⟨.polynomial 57, [43, 70, 40, 17, 62], ⟨259, true, (47551/200000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (47551/200000)⟩, ⟨27, true, (245363/1000000)⟩, ⟨26, true, (19319/200000)⟩, ⟨149, true, (4851/40000)⟩, ⟨139, true, (221273/1000000)⟩, ⟨156, true, (137617/1000000)⟩, ⟨146, true, (41351/250000)⟩, ⟨45, true, (215921/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 14, [40, 86, 73, 2, 25, 87, 56], ⟨46, true, (65761/500000)⟩⟩, ⟨.polynomial 70, [44, 84, 48, 46, 30, 13, 59], ⟨37, true, (93351/500000)⟩⟩, ⟨.polynomial 64, [78, 21, 7, 14, 76, 42, 60], ⟨356, true, (333669/1000000)⟩⟩, ⟨.polynomial 58, [79, 86, 39, 15, 78, 28, 62], ⟨137, true, (207437/1000000)⟩⟩, ⟨.polynomial 65, [93, 86, 1, 94, 91, 25, 60], ⟨36, true, (140867/1000000)⟩⟩, ⟨.polynomial 66, [4, 21, 19, 95, 47, 87, 63], ⟨68, true, (12159/100000)⟩⟩, ⟨.polynomial 59, [13, 86, 77, 8, 47, 25, 69], ⟨256, true, (109889/500000)⟩⟩, ⟨.polynomial 17, [94, 11, 92, 83, 48, 81, 72], ⟨569, true, (9603/62500)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (9603/62500)⟩, ⟨256, true, (109889/500000)⟩, ⟨68, true, (12159/100000)⟩, ⟨36, true, (140867/1000000)⟩, ⟨137, true, (207437/1000000)⟩, ⟨356, true, (333669/1000000)⟩, ⟨37, true, (93351/500000)⟩, ⟨46, true, (65761/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 18, [79, 6, 49, 86, 31, 83, 72], ⟨379, true, (128933/1000000)⟩⟩, ⟨.polynomial 22, [21, 45, 34, 84, 30, 81, 62], ⟨257, true, (15039/100000)⟩⟩, ⟨.polynomial 24, [11, 98, 93], ⟨24, true, (431363/1000000)⟩⟩, ⟨.polynomial 74, [13, 96, 91], ⟨29, true, (56519/200000)⟩⟩, ⟨.polynomial 75, [7, 98, 86], ⟨13, true, (326867/1000000)⟩⟩, ⟨.polynomial 26, [12, 99, 19], ⟨14, true, (194963/500000)⟩⟩, ⟨.polynomial 27, [13, 99, 47], ⟨49, true, (2693/6250)⟩⟩, ⟨.polynomial 28, [102, 101, 20], ⟨15, true, (323617/1000000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (323617/1000000)⟩, ⟨49, true, (2693/6250)⟩, ⟨14, true, (194963/500000)⟩, ⟨13, true, (326867/1000000)⟩, ⟨29, true, (56519/200000)⟩, ⟨24, true, (431363/1000000)⟩, ⟨257, true, (15039/100000)⟩, ⟨379, true, (128933/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨15, true, (323617/1000000)⟩, ⟨49, true, (2693/6250)⟩, ⟨14, true, (194963/500000)⟩, ⟨13, true, (326867/1000000)⟩, ⟨29, true, (56519/200000)⟩, ⟨24, true, (431363/1000000)⟩, ⟨257, true, (15039/100000)⟩, ⟨379, true, (128933/1000000)⟩, ⟨569, true, (9603/62500)⟩, ⟨256, true, (109889/500000)⟩, ⟨68, true, (12159/100000)⟩, ⟨36, true, (140867/1000000)⟩, ⟨137, true, (207437/1000000)⟩, ⟨46, true, (65761/500000)⟩, ⟨259, true, (47551/200000)⟩, ⟨27, true, (245363/1000000)⟩, ⟨149, true, (4851/40000)⟩, ⟨156, true, (137617/1000000)⟩, ⟨479, true, (31717/250000)⟩, ⟨147, true, (75037/500000)⟩, ⟨268, true, (3489/15625)⟩, ⟨239, true, (140679/500000)⟩, ⟨234, true, (1369/10000)⟩, ⟨236, true, (227463/1000000)⟩, ⟨468, true, (71759/250000)⟩, ⟨246, true, (228907/500000)⟩, ⟨124, true, (723997/1000000)⟩, ⟨279, true, (292677/1000000)⟩, ⟨246, false, (61041/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 35, 41, 42, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 29, [66, 64, 8], ⟨59, true, (5307/15625)⟩⟩, ⟨.polynomial 30, [24, 62, 54], ⟨123, true, (413463/1000000)⟩⟩, ⟨.polynomial 31, [64, 8, 53], ⟨245, true, (33639/100000)⟩⟩, ⟨.polynomial 67, [65, 30, 21], ⟨249, true, (102509/200000)⟩⟩, ⟨.polynomial 33, [13, 65, 21], ⟨125, true, (90079/200000)⟩⟩, ⟨.polynomial 34, [66, 25, 52], ⟨128, true, (25581/62500)⟩⟩, ⟨.polynomial 60, [63, 18, 25], ⟨134, true, (450511/1000000)⟩⟩, ⟨.polynomial 35, [64, 14, 25], ⟨349, true, (348801/1000000)⟩⟩]
def state52 : List Endpoint := [⟨349, true, (348801/1000000)⟩, ⟨134, true, (450511/1000000)⟩, ⟨128, true, (25581/62500)⟩, ⟨125, true, (90079/200000)⟩, ⟨249, true, (102509/200000)⟩, ⟨245, true, (33639/100000)⟩, ⟨123, true, (413463/1000000)⟩, ⟨59, true, (5307/15625)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 38, [32, 36], ⟨248, true, (23153/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [54, 71, 76, 24, 11, 35], ⟨147, true, (150137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [55, 72, 77, 25, 11, 6], ⟨479, true, (127157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [56, 73, 78, 26, 11, 6, 63], ⟨157, true, (24317/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [53, 29, 77, 78, 79, 63, 2], ⟨467, true, (101051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [52, 66, 74, 36, 35, 50], ⟨246, false, (152547/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [53, 67, 75, 37, 40, 7], ⟨146, true, (165501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 68, 76, 38, 11, 7, 31], ⟨469, true, (20847/100000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (20847/100000)⟩, ⟨146, true, (165501/1000000)⟩, ⟨246, false, (152547/250000)⟩, ⟨467, true, (101051/1000000)⟩, ⟨157, true, (24317/125000)⟩, ⟨479, true, (127157/1000000)⟩, ⟨147, true, (150137/1000000)⟩, ⟨248, true, (23153/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [55, 69, 77, 39, 11, 71], ⟨156, true, (69051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [54, 2, 78, 42, 39, 15], ⟨236, true, (230487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [55, 3, 79, 43, 9, 12], ⟨268, true, (56517/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [52, 70, 73, 76, 22, 21, 19], ⟨17, true, (337371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [53, 71, 74, 77, 31, 33, 86], ⟨67, true, (55041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 72, 75, 78, 19, 47, 16], ⟨127, true, (60271/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 73, 76, 79, 4, 47, 31], ⟨267, true, (268963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 74, 77, 80, 44, 19, 37], ⟨279, true, (37589/125000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (37589/125000)⟩, ⟨267, true, (268963/1000000)⟩, ⟨127, true, (60271/125000)⟩, ⟨67, true, (55041/500000)⟩, ⟨17, true, (337371/1000000)⟩, ⟨268, true, (56517/250000)⟩, ⟨236, true, (230487/1000000)⟩, ⟨156, true, (69051/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [37, 88, 8], ⟨49, true, (13531/31250)⟩⟩, ⟨.polynomial 44, [91, 90, 8], ⟨15, true, (162051/500000)⟩⟩, ⟨.polynomial 46, [8, 87, 79], ⟨123, true, (416487/1000000)⟩⟩, ⟨.polynomial 76, [89, 5, 17], ⟨124, true, (145061/200000)⟩⟩, ⟨.polynomial 76, [65, 90, 6], ⟨147, false, (301327/1000000)⟩⟩, ⟨.polynomial 47, [91, 6, 16], ⟨246, true, (231507/500000)⟩⟩, ⟨.polynomial 62, [92, 6, 19], ⟨249, true, (520869/1000000)⟩⟩, ⟨.polynomial 48, [40, 92, 14], ⟨125, true, (1409/3125)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (1409/3125)⟩, ⟨249, true, (520869/1000000)⟩, ⟨246, true, (231507/500000)⟩, ⟨147, false, (301327/1000000)⟩, ⟨124, true, (145061/200000)⟩, ⟨123, true, (416487/1000000)⟩, ⟨15, true, (162051/500000)⟩, ⟨49, true, (13531/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨125, true, (1409/3125)⟩, ⟨249, true, (520869/1000000)⟩, ⟨246, true, (231507/500000)⟩, ⟨147, false, (301327/1000000)⟩, ⟨124, true, (145061/200000)⟩, ⟨123, true, (416487/1000000)⟩, ⟨15, true, (162051/500000)⟩, ⟨49, true, (13531/31250)⟩, ⟨279, true, (37589/125000)⟩, ⟨127, true, (60271/125000)⟩, ⟨67, true, (55041/500000)⟩, ⟨17, true, (337371/1000000)⟩, ⟨268, true, (56517/250000)⟩, ⟨469, true, (20847/100000)⟩, ⟨246, false, (152547/250000)⟩, ⟨467, true, (101051/1000000)⟩, ⟨157, true, (24317/125000)⟩, ⟨147, true, (150137/1000000)⟩, ⟨248, true, (23153/200000)⟩, ⟨245, true, (33639/100000)⟩, ⟨59, true, (5307/15625)⟩, ⟨13, true, (326867/1000000)⟩, ⟨29, true, (56519/200000)⟩, ⟨24, true, (431363/1000000)⟩, ⟨68, true, (12159/100000)⟩, ⟨137, true, (207437/1000000)⟩, ⟨46, true, (65761/500000)⟩, ⟨234, true, (1369/10000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 19, 20, 22, 23, 29, 31, 35, 36, 37, 42, 44, 45, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 49, [60, 12, 46], ⟨128, true, (103017/250000)⟩⟩, ⟨.polynomial 63, [57, 26, 18], ⟨134, true, (225287/500000)⟩⟩, ⟨.polynomial 50, [17, 50, 47], ⟨468, true, (287051/1000000)⟩⟩, ⟨.polynomial 51, [30, 63, 8, 5, 39], ⟨236, true, (234537/1000000)⟩⟩, ⟨.polynomial 4, [9, 22, 66, 8, 37], ⟨234, true, (69129/500000)⟩⟩, ⟨.polynomial 52, [0, 64, 10, 6, 41], ⟨239, true, (36439/125000)⟩⟩, ⟨.polynomial 53, [8, 5, 24, 66, 42], ⟨268, true, (5749/25000)⟩⟩, ⟨.polynomial 55, [73, 8, 14, 68, 51], ⟨479, true, (128563/1000000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (128563/1000000)⟩, ⟨268, true, (5749/25000)⟩, ⟨239, true, (36439/125000)⟩, ⟨234, true, (69129/500000)⟩, ⟨236, true, (234537/1000000)⟩, ⟨468, true, (287051/1000000)⟩, ⟨134, true, (225287/500000)⟩, ⟨128, true, (103017/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [75, 59, 14, 65, 36], ⟨45, true, (216147/1000000)⟩⟩, ⟨.polynomial 9, [13, 61, 69, 7, 47], ⟨146, true, (82847/500000)⟩⟩, ⟨.polynomial 10, [10, 62, 70, 64, 48], ⟨156, true, (13817/100000)⟩⟩, ⟨.polynomial 11, [16, 58, 70, 65, 45], ⟨139, true, (111107/500000)⟩⟩, ⟨.polynomial 12, [16, 59, 71, 63, 46], ⟨149, true, (6071/50000)⟩⟩, ⟨.polynomial 73, [39, 71, 76, 15, 43], ⟨26, true, (48759/500000)⟩⟩, ⟨.polynomial 77, [80, 23, 25, 75, 17], ⟨27, true, (126469/500000)⟩⟩, ⟨.polynomial 77, [81, 24, 26, 76, 44], ⟨147, true, (18903/125000)⟩⟩]
def state57 : List Endpoint := [⟨147, true, (18903/125000)⟩, ⟨27, true, (126469/500000)⟩, ⟨26, true, (48759/500000)⟩, ⟨149, true, (6071/50000)⟩, ⟨139, true, (111107/500000)⟩, ⟨156, true, (13817/100000)⟩, ⟨146, true, (82847/500000)⟩, ⟨45, true, (216147/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [38, 65, 36, 17, 57], ⟨259, true, (24209/100000)⟩⟩, ⟨.polynomial 14, [36, 81, 68, 3, 21, 82, 51], ⟨46, true, (32997/250000)⟩⟩, ⟨.polynomial 70, [39, 79, 43, 41, 29, 13, 54], ⟨37, true, (47497/250000)⟩⟩, ⟨.polynomial 71, [29, 37, 64, 42, 43, 80, 33], ⟨78, true, (105161/1000000)⟩⟩, ⟨.polynomial 64, [74, 22, 9, 15, 72, 39, 56], ⟨356, true, (337289/1000000)⟩⟩, ⟨.polynomial 58, [75, 82, 37, 16, 74, 25, 58], ⟨137, true, (3252/15625)⟩⟩, ⟨.polynomial 65, [89, 82, 1, 90, 87, 27, 56], ⟨36, true, (142209/1000000)⟩⟩, ⟨.polynomial 59, [14, 81, 72, 9, 43, 25, 64], ⟨256, true, (5553/25000)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (5553/25000)⟩, ⟨36, true, (142209/1000000)⟩, ⟨137, true, (3252/15625)⟩, ⟨356, true, (337289/1000000)⟩, ⟨78, true, (105161/1000000)⟩, ⟨37, true, (47497/250000)⟩, ⟨46, true, (32997/250000)⟩, ⟨259, true, (24209/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [89, 12, 87, 78, 44, 76, 67], ⟨569, true, (153809/1000000)⟩⟩, ⟨.polynomial 18, [74, 6, 45, 81, 32, 78, 67], ⟨379, true, (25949/200000)⟩⟩, ⟨.polynomial 22, [21, 42, 30, 79, 31, 76, 57], ⟨257, true, (30367/200000)⟩⟩, ⟨.polynomial 74, [13, 90, 85], ⟨29, true, (141759/500000)⟩⟩, ⟨.polynomial 75, [5, 92, 80], ⟨13, true, (328209/1000000)⟩⟩, ⟨.polynomial 26, [11, 93, 19], ⟨14, true, (195341/500000)⟩⟩, ⟨.polynomial 27, [12, 93, 43], ⟨49, true, (216729/500000)⟩⟩, ⟨.polynomial 72, [97, 11, 79], ⟨48, true, (291161/1000000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (291161/1000000)⟩, ⟨49, true, (216729/500000)⟩, ⟨14, true, (195341/500000)⟩, ⟨13, true, (328209/1000000)⟩, ⟨29, true, (141759/500000)⟩, ⟨257, true, (30367/200000)⟩, ⟨379, true, (25949/200000)⟩, ⟨569, true, (153809/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨48, true, (291161/1000000)⟩, ⟨49, true, (216729/500000)⟩, ⟨14, true, (195341/500000)⟩, ⟨13, true, (328209/1000000)⟩, ⟨29, true, (141759/500000)⟩, ⟨257, true, (30367/200000)⟩, ⟨379, true, (25949/200000)⟩, ⟨569, true, (153809/1000000)⟩, ⟨256, true, (5553/25000)⟩, ⟨137, true, (3252/15625)⟩, ⟨46, true, (32997/250000)⟩, ⟨259, true, (24209/100000)⟩, ⟨147, true, (18903/125000)⟩, ⟨27, true, (126469/500000)⟩, ⟨149, true, (6071/50000)⟩, ⟨156, true, (13817/100000)⟩, ⟨479, true, (128563/1000000)⟩, ⟨268, true, (5749/25000)⟩, ⟨239, true, (36439/125000)⟩, ⟨234, true, (69129/500000)⟩, ⟨236, true, (234537/1000000)⟩, ⟨468, true, (287051/1000000)⟩, ⟨246, true, (231507/500000)⟩, ⟨279, true, (37589/125000)⟩, ⟨127, true, (60271/125000)⟩, ⟨246, false, (152547/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17, 19, 21, 24, 25, 26, 27, 28, 29, 34, 40, 41, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 28, [62, 61, 15], ⟨15, true, (32417/100000)⟩⟩, ⟨.polynomial 29, [63, 61, 8], ⟨59, true, (339809/1000000)⟩⟩, ⟨.polynomial 30, [22, 59, 51], ⟨123, true, (420537/1000000)⟩⟩, ⟨.polynomial 31, [61, 8, 50], ⟨245, true, (67567/200000)⟩⟩, ⟨.polynomial 78, [62, 28, 16], ⟨124, true, (90799/125000)⟩⟩, ⟨.polynomial 67, [63, 28, 21], ⟨249, true, (20891/40000)⟩⟩, ⟨.polynomial 33, [14, 63, 21], ⟨125, true, (45329/100000)⟩⟩, ⟨.polynomial 34, [64, 24, 50], ⟨128, true, (10399/25000)⟩⟩]
def state60 : List Endpoint := [⟨128, true, (10399/25000)⟩, ⟨125, true, (45329/100000)⟩, ⟨249, true, (20891/40000)⟩, ⟨124, true, (90799/125000)⟩, ⟨245, true, (67567/200000)⟩, ⟨123, true, (420537/1000000)⟩, ⟨59, true, (339809/1000000)⟩, ⟨15, true, (32417/100000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [61, 17, 20], ⟨134, true, (7068/15625)⟩⟩, ⟨.polynomial 35, [62, 15, 25], ⟨349, true, (87827/250000)⟩⟩, ⟨.polynomial 38, [31, 35], ⟨248, true, (115833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [52, 69, 74, 24, 12, 5], ⟨479, true, (8051/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [53, 70, 75, 25, 11, 5, 60], ⟨157, true, (195001/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [51, 28, 74, 75, 76, 60, 25], ⟨467, true, (25301/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [50, 63, 71, 34, 33, 48], ⟨246, false, (609997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [51, 64, 72, 35, 10, 6], ⟨146, true, (83049/500000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (83049/500000)⟩, ⟨246, false, (609997/1000000)⟩, ⟨467, true, (25301/250000)⟩, ⟨157, true, (195001/1000000)⟩, ⟨479, true, (8051/62500)⟩, ⟨248, true, (115833/1000000)⟩, ⟨349, true, (87827/250000)⟩, ⟨134, true, (7068/15625)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 65, 73, 36, 10, 6, 30], ⟨469, true, (105149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 66, 74, 37, 10, 68], ⟨156, true, (13851/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [52, 2, 75, 40, 37, 15], ⟨236, true, (236821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [53, 3, 76, 41, 8, 11], ⟨268, true, (29003/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [50, 67, 70, 73, 23, 22, 19], ⟨17, true, (8453/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 68, 71, 74, 18, 16, 14], ⟨127, true, (487491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 69, 72, 75, 3, 44, 30], ⟨267, true, (272659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [53, 70, 73, 76, 41, 17, 34], ⟨279, true, (4801/15625)⟩⟩]
def state62 : List Endpoint := [⟨279, true, (4801/15625)⟩, ⟨267, true, (272659/1000000)⟩, ⟨127, true, (487491/1000000)⟩, ⟨17, true, (8453/25000)⟩, ⟨268, true, (29003/125000)⟩, ⟨236, true, (236821/1000000)⟩, ⟨156, true, (13851/100000)⟩, ⟨469, true, (105149/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 43, [34, 84, 7], ⟨49, true, (217643/500000)⟩⟩, ⟨.polynomial 44, [87, 86, 7], ⟨15, true, (32451/100000)⟩⟩, ⟨.polynomial 46, [7, 83, 75], ⟨123, true, (422821/1000000)⟩⟩, ⟨.polynomial 76, [85, 5, 39], ⟨124, true, (146343/200000)⟩⟩, ⟨.polynomial 76, [62, 86, 6], ⟨147, false, (74001/250000)⟩⟩, ⟨.polynomial 47, [87, 6, 15], ⟨246, true, (466863/1000000)⟩⟩, ⟨.polynomial 62, [88, 6, 18], ⟨249, true, (13227/25000)⟩⟩, ⟨.polynomial 48, [39, 88, 13], ⟨125, true, (45363/100000)⟩⟩]
def state63 : List Endpoint := [⟨125, true, (45363/100000)⟩, ⟨249, true, (13227/25000)⟩, ⟨246, true, (466863/1000000)⟩, ⟨147, false, (74001/250000)⟩, ⟨124, true, (146343/200000)⟩, ⟨123, true, (422821/1000000)⟩, ⟨15, true, (32451/100000)⟩, ⟨49, true, (217643/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨125, true, (45363/100000)⟩, ⟨249, true, (13227/25000)⟩, ⟨246, true, (466863/1000000)⟩, ⟨147, false, (74001/250000)⟩, ⟨124, true, (146343/200000)⟩, ⟨123, true, (422821/1000000)⟩, ⟨15, true, (32451/100000)⟩, ⟨49, true, (217643/500000)⟩, ⟨279, true, (4801/15625)⟩, ⟨267, true, (272659/1000000)⟩, ⟨127, true, (487491/1000000)⟩, ⟨17, true, (8453/25000)⟩, ⟨268, true, (29003/125000)⟩, ⟨469, true, (105149/500000)⟩, ⟨246, false, (609997/1000000)⟩, ⟨467, true, (25301/250000)⟩, ⟨157, true, (195001/1000000)⟩, ⟨248, true, (115833/1000000)⟩, ⟨134, true, (7068/15625)⟩, ⟨245, true, (67567/200000)⟩, ⟨59, true, (339809/1000000)⟩, ⟨48, true, (291161/1000000)⟩, ⟨29, true, (141759/500000)⟩, ⟨46, true, (32997/250000)⟩, ⟨149, true, (6071/50000)⟩, ⟨234, true, (69129/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 21, 23, 28, 30, 32, 36, 42, 46, 51, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [56, 12, 43], ⟨128, true, (52253/125000)⟩⟩, ⟨.polynomial 50, [16, 46, 43], ⟨468, true, (71801/250000)⟩⟩, ⟨.polynomial 51, [27, 58, 7, 4, 36], ⟨236, true, (59971/250000)⟩⟩, ⟨.polynomial 4, [8, 20, 61, 7, 34], ⟨234, true, (139881/1000000)⟩⟩, ⟨.polynomial 52, [0, 59, 9, 5, 38], ⟨239, true, (149877/500000)⟩⟩, ⟨.polynomial 55, [67, 6, 12, 62, 46], ⟨479, true, (129979/1000000)⟩⟩, ⟨.polynomial 79, [25, 30, 10, 52, 39], ⟨145, true, (62219/500000)⟩⟩, ⟨.polynomial 56, [70, 0, 13, 60, 33], ⟨45, true, (216989/1000000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (216989/1000000)⟩, ⟨145, true, (62219/500000)⟩, ⟨479, true, (129979/1000000)⟩, ⟨239, true, (149877/500000)⟩, ⟨234, true, (139881/1000000)⟩, ⟨236, true, (59971/250000)⟩, ⟨468, true, (71801/250000)⟩, ⟨128, true, (52253/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 9, [12, 56, 64, 26, 44], ⟨146, true, (2607/15625)⟩⟩, ⟨.polynomial 10, [9, 57, 65, 59, 45], ⟨156, true, (69279/500000)⟩⟩, ⟨.polynomial 11, [15, 54, 65, 60, 42], ⟨139, true, (55729/250000)⟩⟩, ⟨.polynomial 12, [15, 55, 66, 4, 43], ⟨149, true, (3061/25000)⟩⟩, ⟨.polynomial 73, [35, 66, 71, 14, 40], ⟨26, true, (3929/40000)⟩⟩, ⟨.polynomial 77, [75, 23, 24, 70, 16], ⟨27, true, (129697/500000)⟩⟩, ⟨.polynomial 77, [76, 24, 25, 71, 41], ⟨147, true, (19043/125000)⟩⟩, ⟨.polynomial 57, [37, 61, 35, 16, 54], ⟨259, true, (15351/62500)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (15351/62500)⟩, ⟨147, true, (19043/125000)⟩, ⟨27, true, (129697/500000)⟩, ⟨26, true, (3929/40000)⟩, ⟨149, true, (3061/25000)⟩, ⟨139, true, (55729/250000)⟩, ⟨156, true, (69279/500000)⟩, ⟨146, true, (2607/15625)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 14, [35, 76, 9, 3, 20, 77, 48], ⟨46, true, (133071/1000000)⟩⟩, ⟨.polynomial 64, [67, 19, 7, 13, 65, 36, 51], ⟨356, true, (170043/500000)⟩⟩, ⟨.polynomial 58, [68, 75, 34, 14, 67, 22, 53], ⟨137, true, (26193/125000)⟩⟩, ⟨.polynomial 65, [82, 75, 1, 83, 80, 24, 51], ⟨36, true, (143221/1000000)⟩⟩, ⟨.polynomial 66, [3, 19, 18, 84, 41, 76, 54], ⟨68, true, (3901/31250)⟩⟩, ⟨.polynomial 59, [13, 75, 67, 8, 41, 23, 60], ⟨256, true, (223939/1000000)⟩⟩, ⟨.polynomial 17, [83, 11, 81, 72, 42, 70, 62], ⟨569, true, (15393/100000)⟩⟩, ⟨.polynomial 22, [19, 39, 27, 72, 28, 70, 52], ⟨257, true, (76811/500000)⟩⟩]
def state66 : List Endpoint := [⟨257, true, (76811/500000)⟩, ⟨569, true, (15393/100000)⟩, ⟨256, true, (223939/1000000)⟩, ⟨68, true, (3901/31250)⟩, ⟨36, true, (143221/1000000)⟩, ⟨137, true, (26193/125000)⟩, ⟨356, true, (170043/500000)⟩, ⟨46, true, (133071/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 24, [10, 86, 81], ⟨24, true, (222697/500000)⟩⟩, ⟨.polynomial 74, [12, 84, 79], ⟨29, true, (11369/40000)⟩⟩, ⟨.polynomial 75, [6, 86, 74], ⟨13, true, (329221/1000000)⟩⟩, ⟨.polynomial 26, [10, 87, 18], ⟨14, true, (392919/1000000)⟩⟩, ⟨.polynomial 27, [11, 87, 41], ⟨49, true, (436369/1000000)⟩⟩, ⟨.polynomial 28, [90, 89, 19], ⟨15, true, (162279/500000)⟩⟩, ⟨.polynomial 29, [91, 89, 7], ⟨59, true, (33993/100000)⟩⟩, ⟨.polynomial 30, [28, 87, 79], ⟨123, true, (106471/250000)⟩⟩]
def state67 : List Endpoint := [⟨123, true, (106471/250000)⟩, ⟨59, true, (33993/100000)⟩, ⟨15, true, (162279/500000)⟩, ⟨49, true, (436369/1000000)⟩, ⟨14, true, (392919/1000000)⟩, ⟨13, true, (329221/1000000)⟩, ⟨29, true, (11369/40000)⟩, ⟨24, true, (222697/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 31, [89, 8, 79], ⟨245, true, (169811/500000)⟩⟩, ⟨.polynomial 78, [90, 43, 18], ⟨124, true, (146567/200000)⟩⟩, ⟨.polynomial 67, [91, 42, 28], ⟨249, true, (530243/1000000)⟩⟩, ⟨.polynomial 33, [13, 91, 25], ⟨125, true, (455497/1000000)⟩⟩, ⟨.polynomial 60, [88, 17, 21], ⟨134, true, (56861/125000)⟩⟩, ⟨.polynomial 38, [35, 51], ⟨248, true, (115949/1000000)⟩⟩, ⟨.polynomial 80, [31], ⟨134, false, (437781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [80, 96, 101, 25, 10, 4], ⟨479, true, (65141/500000)⟩⟩]
def state68 : List Endpoint := [⟨479, true, (65141/500000)⟩, ⟨134, false, (437781/500000)⟩, ⟨248, true, (115949/1000000)⟩, ⟨134, true, (56861/125000)⟩, ⟨125, true, (455497/1000000)⟩, ⟨249, true, (530243/1000000)⟩, ⟨124, true, (146567/200000)⟩, ⟨245, true, (169811/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨479, true, (65141/500000)⟩, ⟨134, false, (437781/500000)⟩, ⟨248, true, (115949/1000000)⟩, ⟨134, true, (56861/125000)⟩, ⟨125, true, (455497/1000000)⟩, ⟨249, true, (530243/1000000)⟩, ⟨124, true, (146567/200000)⟩, ⟨245, true, (169811/500000)⟩, ⟨123, true, (106471/250000)⟩, ⟨59, true, (33993/100000)⟩, ⟨15, true, (162279/500000)⟩, ⟨14, true, (392919/1000000)⟩, ⟨13, true, (329221/1000000)⟩, ⟨29, true, (11369/40000)⟩, ⟨24, true, (222697/500000)⟩, ⟨256, true, (223939/1000000)⟩, ⟨68, true, (3901/31250)⟩, ⟨36, true, (143221/1000000)⟩, ⟨46, true, (133071/1000000)⟩, ⟨259, true, (15351/62500)⟩, ⟨147, true, (19043/125000)⟩, ⟨27, true, (129697/500000)⟩, ⟨149, true, (3061/25000)⟩, ⟨156, true, (69279/500000)⟩, ⟨145, true, (62219/500000)⟩, ⟨239, true, (149877/500000)⟩, ⟨234, true, (139881/1000000)⟩, ⟨236, true, (59971/250000)⟩, ⟨246, true, (466863/1000000)⟩, ⟨267, true, (272659/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨469, false, (1778931/3137500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (3294199257/3937562500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 23, 24, 25, 26, 28, 30, 33, 35, 36, 37, 42, 49, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [44, 59, 64, 21, 10, 4, 24], ⟨157, true, (196031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [42, 24, 63, 64, 65, 50, 21], ⟨467, true, (50681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [41, 52, 60, 29, 28, 39], ⟨246, false, (76221/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [42, 53, 61, 30, 43, 4], ⟨346, false, (721809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [43, 54, 62, 31, 10, 7], ⟨146, true, (167363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [44, 55, 63, 32, 9, 57], ⟨156, true, (138821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [43, 1, 64, 34, 32, 14], ⟨236, true, (30211/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,6, false⟩, [4, 5, 36, 66, 4], ⟨267, false, (207703/500000)⟩⟩]
def state69 : List Endpoint := [⟨267, false, (207703/500000)⟩, ⟨236, true, (30211/125000)⟩, ⟨156, true, (138821/1000000)⟩, ⟨146, true, (167363/1000000)⟩, ⟨346, false, (721809/1000000)⟩, ⟨246, false, (76221/125000)⟩, ⟨467, true, (50681/500000)⟩, ⟨157, true, (196031/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [41, 57, 59, 62, 20, 19, 18], ⟨17, true, (338997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [42, 58, 60, 63, 26, 27, 72], ⟨67, true, (110853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [43, 59, 61, 64, 18, 16, 14], ⟨127, true, (246217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 60, 62, 65, 4, 39, 26], ⟨267, true, (137741/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 61, 63, 66, 37, 17, 31], ⟨279, true, (312601/1000000)⟩⟩, ⟨.polynomial 44, [76, 75, 7], ⟨15, true, (324821/1000000)⟩⟩, ⟨.polynomial 46, [7, 72, 64], ⟨123, true, (53461/125000)⟩⟩, ⟨.polynomial 76, [74, 4, 35], ⟨124, true, (368889/500000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (368889/500000)⟩, ⟨123, true, (53461/125000)⟩, ⟨15, true, (324821/1000000)⟩, ⟨279, true, (312601/1000000)⟩, ⟨267, true, (137741/500000)⟩, ⟨127, true, (246217/500000)⟩, ⟨67, true, (110853/1000000)⟩, ⟨17, true, (338997/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 76, [53, 75, 5], ⟨147, false, (291061/1000000)⟩⟩, ⟨.polynomial 47, [76, 5, 15], ⟨246, true, (117461/250000)⟩⟩, ⟨.polynomial 62, [77, 5, 18], ⟨249, true, (535883/1000000)⟩⟩, ⟨.polynomial 48, [34, 77, 13], ⟨125, true, (5697/12500)⟩⟩, ⟨.polynomial 50, [18, 67, 65], ⟨468, true, (143681/500000)⟩⟩, ⟨.polynomial 51, [47, 79, 6, 3, 58], ⟨236, true, (244103/1000000)⟩⟩, ⟨.polynomial 4, [7, 24, 82, 6, 56], ⟨234, true, (17661/125000)⟩⟩, ⟨.polynomial 52, [0, 80, 8, 4, 60], ⟨239, true, (306459/1000000)⟩⟩]
def state71 : List Endpoint := [⟨239, true, (306459/1000000)⟩, ⟨234, true, (17661/125000)⟩, ⟨236, true, (244103/1000000)⟩, ⟨468, true, (143681/500000)⟩, ⟨125, true, (5697/12500)⟩, ⟨249, true, (535883/1000000)⟩, ⟨246, true, (117461/250000)⟩, ⟨147, false, (291061/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [1, 3, 6, 77, 20], ⟨248, true, (7299/62500)⟩⟩, ⟨.polynomial 79, [32, 47, 9, 73, 61], ⟨145, true, (31431/250000)⟩⟩, ⟨.polynomial 56, [91, 0, 12, 81, 56], ⟨45, true, (109027/500000)⟩⟩, ⟨.polynomial 9, [11, 77, 85, 30, 66], ⟨146, true, (8403/50000)⟩⟩, ⟨.polynomial 10, [8, 78, 86, 80, 67], ⟨156, true, (69429/500000)⟩⟩, ⟨.polynomial 11, [14, 75, 86, 81, 64], ⟨139, true, (44691/200000)⟩⟩, ⟨.polynomial 73, [48, 86, 91, 12, 62], ⟨26, true, (24723/250000)⟩⟩, ⟨.polynomial 77, [95, 20, 22, 90, 14], ⟨27, true, (265659/1000000)⟩⟩]
def state72 : List Endpoint := [⟨27, true, (265659/1000000)⟩, ⟨26, true, (24723/250000)⟩, ⟨139, true, (44691/200000)⟩, ⟨156, true, (69429/500000)⟩, ⟨146, true, (8403/50000)⟩, ⟨45, true, (109027/500000)⟩, ⟨145, true, (31431/250000)⟩, ⟨248, true, (7299/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨27, true, (265659/1000000)⟩, ⟨26, true, (24723/250000)⟩, ⟨139, true, (44691/200000)⟩, ⟨156, true, (69429/500000)⟩, ⟨146, true, (8403/50000)⟩, ⟨45, true, (109027/500000)⟩, ⟨145, true, (31431/250000)⟩, ⟨248, true, (7299/62500)⟩, ⟨239, true, (306459/1000000)⟩, ⟨234, true, (17661/125000)⟩, ⟨236, true, (244103/1000000)⟩, ⟨468, true, (143681/500000)⟩, ⟨249, true, (535883/1000000)⟩, ⟨246, true, (117461/250000)⟩, ⟨147, false, (291061/1000000)⟩, ⟨124, true, (368889/500000)⟩, ⟨123, true, (53461/125000)⟩, ⟨127, true, (246217/500000)⟩, ⟨67, true, (110853/1000000)⟩, ⟨17, true, (338997/1000000)⟩, ⟨267, false, (207703/500000)⟩, ⟨246, false, (76221/125000)⟩, ⟨157, true, (196031/1000000)⟩, ⟨245, true, (169811/500000)⟩, ⟨59, true, (33993/100000)⟩, ⟨29, true, (11369/40000)⟩, ⟨24, true, (222697/500000)⟩, ⟨68, true, (3901/31250)⟩, ⟨135, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 23, 24, 29, 31, 39, 41, 45, 46, 48, 62, 63, 65, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 77, [58, 17, 19, 53, 29], ⟨147, true, (76709/500000)⟩⟩, ⟨.polynomial 57, [26, 43, 25, 13, 37], ⟨259, true, (124263/500000)⟩⟩, ⟨.polynomial 14, [25, 58, 8, 3, 17, 59, 33], ⟨46, true, (134191/1000000)⟩⟩, ⟨.polynomial 71, [21, 10, 42, 29, 30, 56, 24], ⟨78, true, (108199/1000000)⟩⟩, ⟨.polynomial 64, [50, 17, 7, 13, 48, 27, 36], ⟨356, true, (85587/250000)⟩⟩, ⟨.polynomial 58, [51, 58, 27, 14, 50, 20, 38], ⟨137, true, (21097/100000)⟩⟩, ⟨.polynomial 65, [65, 58, 1, 66, 63, 22, 37], ⟨36, true, (144011/1000000)⟩⟩, ⟨.polynomial 59, [12, 57, 49, 8, 31, 20, 43], ⟨256, true, (112703/500000)⟩⟩]
def state73 : List Endpoint := [⟨256, true, (112703/500000)⟩, ⟨36, true, (144011/1000000)⟩, ⟨137, true, (21097/100000)⟩, ⟨356, true, (85587/250000)⟩, ⟨78, true, (108199/1000000)⟩, ⟨46, true, (134191/1000000)⟩, ⟨259, true, (124263/500000)⟩, ⟨147, true, (76709/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 17, [65, 10, 63, 54, 32, 52, 45], ⟨569, true, (154023/1000000)⟩⟩, ⟨.polynomial 24, [9, 67, 62], ⟨24, true, (451659/1000000)⟩⟩, ⟨.polynomial 75, [3, 66, 54], ⟨13, true, (330011/1000000)⟩⟩, ⟨.polynomial 26, [8, 67, 15], ⟨14, true, (395251/1000000)⟩⟩, ⟨.polynomial 72, [70, 8, 53], ⟨48, true, (294199/1000000)⟩⟩, ⟨.polynomial 28, [70, 69, 16], ⟨15, true, (162429/500000)⟩⟩, ⟨.polynomial 29, [71, 69, 5], ⟨59, true, (340023/1000000)⟩⟩, ⟨.polynomial 30, [25, 67, 59], ⟨123, true, (430103/1000000)⟩⟩]
def state74 : List Endpoint := [⟨123, true, (430103/1000000)⟩, ⟨59, true, (340023/1000000)⟩, ⟨15, true, (162429/500000)⟩, ⟨48, true, (294199/1000000)⟩, ⟨14, true, (395251/1000000)⟩, ⟨13, true, (330011/1000000)⟩, ⟨24, true, (451659/1000000)⟩, ⟨569, true, (154023/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨123, true, (430103/1000000)⟩, ⟨59, true, (340023/1000000)⟩, ⟨15, true, (162429/500000)⟩, ⟨48, true, (294199/1000000)⟩, ⟨14, true, (395251/1000000)⟩, ⟨13, true, (330011/1000000)⟩, ⟨24, true, (451659/1000000)⟩, ⟨256, true, (112703/500000)⟩, ⟨137, true, (21097/100000)⟩, ⟨78, true, (108199/1000000)⟩, ⟨259, true, (124263/500000)⟩, ⟨147, true, (76709/500000)⟩, ⟨27, true, (265659/1000000)⟩, ⟨156, true, (69429/500000)⟩, ⟨239, true, (306459/1000000)⟩, ⟨234, true, (17661/125000)⟩, ⟨236, true, (244103/1000000)⟩, ⟨468, true, (143681/500000)⟩, ⟨246, true, (117461/250000)⟩, ⟨147, false, (291061/1000000)⟩, ⟨127, true, (246217/500000)⟩, ⟨267, false, (207703/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 19, 24, 25, 26, 27, 29, 30, 33, 36, 44, 46, 48, 50, 51, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 77] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 78, [39, 20, 11], ⟨124, true, (184713/250000)⟩⟩, ⟨.polynomial 60, [36, 9, 12], ⟨134, true, (114347/250000)⟩⟩, ⟨.polynomial 82, [18, 23], ⟨237, true, (7249/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [30, 42, 47, 15, 4, 13, 33], ⟨579, true, (18407/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [30, 17, 46, 47, 48, 35, 15], ⟨467, true, (101513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [30, 37, 43, 21, 4, 3], ⟨146, true, (168563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [30, 0, 44, 24, 21, 6], ⟨236, true, (245547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [30, 38, 40, 42, 12, 11, 9], ⟨17, true, (84949/250000)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (84949/250000)⟩, ⟨236, true, (245547/1000000)⟩, ⟨146, true, (168563/1000000)⟩, ⟨467, true, (101513/1000000)⟩, ⟨579, true, (18407/125000)⟩, ⟨237, true, (7249/50000)⟩, ⟨134, true, (114347/250000)⟩, ⟨124, true, (184713/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [31, 39, 41, 43, 1, 26, 15], ⟨267, true, (138861/500000)⟩⟩]
def state76 : List Endpoint := [⟨267, true, (138861/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-340023/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-306459/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-430103/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-184713/250000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-143681/500000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-7249/50000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-84949/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-76709/500000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-108199/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-138861/500000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-117461/250000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-451659/1000000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-294199/1000000),[])]
def factor31 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-162429/500000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-18407/125000),[])]
def factor35 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((291061/1000000),[])]
def factor36 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-101513/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (340023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((340023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (306459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((306459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (430103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((430103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (184713/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((184713/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨468, true, (143681/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((143681/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (7249/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((7249/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (84949/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((84949/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (76709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((76709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (108199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((108199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (138861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((138861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (117461/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((117461/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (451659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((451659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (294199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((294199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (162429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((162429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨579, true, (18407/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((18407/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, false, (291061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((291061/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (101513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((101513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((246749/1000000),(93757/250000)), ((190213/1000000),(44041/125000)), ((353373/500000),(854883/1000000)), ((17927/31250),(777897/1000000)), ((67351/100000),(72661/100000)), ((717611/1000000),(804813/1000000)), ((166647/1000000),(135793/500000)), ((434403/1000000),(26957/50000)), ((649099/1000000),(854883/1000000)), ((75873/250000),(614509/1000000)), ((877959/1000000),1), ((137037/1000000),(219083/500000)), ((7817/31250),(32649/100000)), ((471409/500000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(192893/500000)), ((307107/500000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((652399/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((774679/1000000),1), ((31/251),(34597/62500)), ((222103/1000000),(488559/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(488559/1000000)⟩, ⟨1,1,false,(142509/250000)⟩, ⟨2,1,false,(192893/500000)⟩, ⟨2,2,true,(307107/500000)⟩, ⟨2,5,true,(285597/500000)⟩, ⟨3,5,true,(652399/1000000)⟩, ⟨4,12,true,(222103/1000000)⟩, ⟨5,10,true,(774679/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(192893/500000)), ((307107/500000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(777897/1000000)), ((652399/1000000),(26021/31250)), ((131139/1000000),(196553/500000)), ((88279/250000),(300993/500000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((774679/1000000),1), ((31/251),(548641/1000000)), ((222103/1000000),(488559/1000000)), ((435599/500000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(43291/50000)⟩, ⟨7,4,false,(777897/1000000)⟩, ⟨8,5,false,(26021/31250)⟩, ⟨8,13,true,(435599/500000)⟩, ⟨9,11,false,(548641/1000000)⟩, ⟨10,6,true,(131139/1000000)⟩, ⟨11,6,false,(196553/500000)⟩, ⟨11,7,false,(300993/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(37749/100000)), ((31/251),(192893/500000)), ((307107/500000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(777897/1000000)), ((652399/1000000),(26021/31250)), ((131139/1000000),(39819/125000)), ((88279/250000),(300993/500000)), ((135887/250000),(220/251)), ((110461/500000),(22427/31250)), ((774679/1000000),1), ((31/251),(548641/1000000)), ((222103/1000000),(488559/1000000)), ((435599/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(192539/1000000)⟩, ⟨13,0,false,(111249/250000)⟩, ⟨13,8,true,(119787/250000)⟩, ⟨14,9,false,(22427/31250)⟩, ⟨15,9,true,(110461/500000)⟩, ⟨16,8,true,(135887/250000)⟩, ⟨17,0,false,(37749/100000)⟩, ⟨17,6,false,(39819/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(37749/100000)), ((31/251),(192893/500000)), ((307107/500000),(868861/1000000)), ((23343/55000),(26021/31250)), ((529671/1000000),(777897/1000000)), ((652399/1000000),(26021/31250)), ((3083/20000),(135793/500000)), ((434403/1000000),(300993/500000)), ((32327/50000),(220/251)), ((10417/40000),(22427/31250)), ((774679/1000000),1), ((31/251),(548641/1000000)), ((222103/1000000),(488559/1000000)), ((435599/500000),1)]
def cutGroup3 : List Cut := [⟨17,7,true,(390819/1000000)⟩, ⟨18,6,true,(3083/20000)⟩, ⟨19,9,true,(10417/40000)⟩, ⟨20,8,true,(32327/50000)⟩, ⟨21,6,false,(135793/500000)⟩, ⟨21,7,true,(434403/1000000)⟩, ⟨22,3,false,(26021/31250)⟩, ⟨23,2,false,(868861/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((246749/1000000),(93757/250000)), ((190213/1000000),(192893/500000)), ((307107/500000),(868861/1000000)), ((214073/500000),(777897/1000000)), ((138667/250000),(777897/1000000)), ((652399/1000000),(26021/31250)), ((3083/20000),(135793/500000)), ((434403/1000000),(300993/500000)), ((32327/50000),(220/251)), ((10417/40000),(22427/31250)), ((774679/1000000),1), ((31/251),(548641/1000000)), ((222103/1000000),(488559/1000000)), ((435599/500000),1)]
def cutGroup4 : List Cut := [⟨24,1,true,(131139/1000000)⟩, ⟨25,3,false,(777897/1000000)⟩, ⟨26,3,true,(214073/500000)⟩, ⟨27,0,false,(93757/250000)⟩, ⟨27,4,true,(138667/250000)⟩, ⟨28,0,true,(126063/1000000)⟩, ⟨29,0,true,(246749/1000000)⟩, ⟨29,1,true,(190213/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((246749/1000000),(93757/250000)), ((190213/1000000),(44041/125000)), ((307107/500000),(868861/1000000)), ((17927/31250),(777897/1000000)), ((67351/100000),(777897/1000000)), ((664359/1000000),(26021/31250)), ((3083/20000),(135793/500000)), ((434403/1000000),(300993/500000)), ((32327/50000),(220/251)), ((10417/40000),(22427/31250)), ((774679/1000000),1), ((137037/1000000),(241849/500000)), ((222103/1000000),(32649/100000)), ((22473/25000),1)]
def cutGroup5 : List Cut := [⟨29,3,true,(17927/31250)⟩, ⟨30,11,false,(241849/500000)⟩, ⟨0,4,true,(67351/100000)⟩, ⟨0,12,false,(32649/100000)⟩, ⟨0,13,true,(22473/25000)⟩, ⟨31,5,true,(664359/1000000)⟩, ⟨32,11,true,(137037/1000000)⟩, ⟨2,1,false,(44041/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((246749/1000000),(93757/250000)), ((190213/1000000),(44041/125000)), ((353373/500000),(854883/1000000)), ((17927/31250),(777897/1000000)), ((67351/100000),(72661/100000)), ((717611/1000000),(26021/31250)), ((3083/20000),(135793/500000)), ((434403/1000000),(300993/500000)), ((32327/50000),(220/251)), ((10417/40000),(22427/31250)), ((877959/1000000),1), ((137037/1000000),(230383/500000)), ((7817/31250),(32649/100000)), ((22473/25000),1)]
def cutGroup6 : List Cut := [⟨2,2,true,(353373/500000)⟩, ⟨3,5,true,(717611/1000000)⟩, ⟨4,12,true,(7817/31250)⟩, ⟨5,2,false,(854883/1000000)⟩, ⟨5,10,true,(877959/1000000)⟩, ⟨5,11,false,(230383/500000)⟩, ⟨6,4,false,(365797/500000)⟩, ⟨7,4,false,(72661/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((246749/1000000),(93757/250000)), ((190213/1000000),(44041/125000)), ((353373/500000),(854883/1000000)), ((17927/31250),(777897/1000000)), ((67351/100000),(72661/100000)), ((717611/1000000),(804813/1000000)), ((166647/1000000),(135793/500000)), ((434403/1000000),(26957/50000)), ((32327/50000),(854883/1000000)), ((10417/40000),(633993/1000000)), ((877959/1000000),1), ((137037/1000000),(219083/500000)), ((7817/31250),(32649/100000)), ((471409/500000),1)]
def cutGroup7 : List Cut := [⟨8,5,false,(804813/1000000)⟩, ⟨8,13,true,(471409/500000)⟩, ⟨9,11,false,(219083/500000)⟩, ⟨10,6,true,(166647/1000000)⟩, ⟨11,7,false,(26957/50000)⟩, ⟨33,8,false,(854883/1000000)⟩, ⟨34,9,false,(22073/31250)⟩, ⟨14,9,false,(633993/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨35,9,true,(75873/250000)⟩, ⟨16,8,true,(649099/1000000)⟩, ⟨36,9,false,(614509/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_false p hbox hs hstate76


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmm
