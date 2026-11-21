module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRpmppm

/-! The scalar contradiction of the HA/CR route Rpmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmmp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) true hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((19128241/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-395852320543/12550000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((5979681/251000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-24300434239731/690250000000000))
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
  have hf6 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-10518495223/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((40382625616951/3150050000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-19756929231/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5148990955479/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,9) false (126086099/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((126086099/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (10468752189/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10468752189/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (70528599/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((70528599/125500000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,9) true (60915708041/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((60915708041/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (14371386680651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14371386680651/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (482263837/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-482263837/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274277944917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274277944917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 false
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
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 6 8
def clause : Clause := [[(-1,[236, 58]), (-1,[368, 25]), (1,[268, 35]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 7 8
def clause : Clause := [[(-1,[237, 58]), (-1,[378, 25]), (-1,[278, 35]), (1,[238, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(-1,[134, 278]), (-1,[148, 237]), (1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(-1,[135, 278]), (-1,[158, 237]), (1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(1,[234, 178]), (-1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (8,6,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1868689/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (1,[235, 78]), (-1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,2,3) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (107/200) (38/125) (1868689/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (107/200) (14371386680651/50200000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (14371386680651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14371386680651/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 57, 64, 62, 12], ⟨25, true, (41819/200000)⟩⟩, ⟨.polynomial 1, [52, 40, 51, 45, 6], ⟨239, true, (7451/40000)⟩⟩, ⟨.polynomial 2, [70, 32, 64, 50, 15], ⟨235, true, (278349/1000000)⟩⟩, ⟨.polynomial 3, [65, 36, 63, 39, 19], ⟨358, true, (50693/500000)⟩⟩, ⟨.polynomial 4, [52, 36, 2, 37, 13], ⟨389, true, (147269/1000000)⟩⟩, ⟨.polynomial 5, [40, 27, 38, 28, 7], ⟨148, true, (5201/40000)⟩⟩, ⟨.polynomial 6, [52, 35, 48, 41, 13], ⟨146, true, (76277/500000)⟩⟩, ⟨.polynomial 7, [50, 36, 49, 38, 14], ⟨156, true, (24879/200000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (24879/200000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨389, true, (147269/1000000)⟩, ⟨358, true, (50693/500000)⟩, ⟨235, true, (278349/1000000)⟩, ⟨239, true, (7451/40000)⟩, ⟨25, true, (41819/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 27, 47, 39, 12], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 9, [55, 28, 48, 32, 13], ⟨149, true, (103437/1000000)⟩⟩, ⟨.polynomial 10, [50, 29, 49, 30, 14], ⟨189, true, (11449/100000)⟩⟩, ⟨.polynomial 11, [61, 70, 40, 10, 53, 73, 22], ⟨236, true, (71707/500000)⟩⟩, ⟨.polynomial 12, [0, 70, 37, 11, 60, 71, 27], ⟨268, true, (13201/100000)⟩⟩, ⟨.polynomial 13, [62, 71, 37, 12, 50, 75, 19], ⟨57, true, (102769/500000)⟩⟩, ⟨.polynomial 14, [56, 0, 32, 13, 55, 73, 25], ⟨267, true, (4887/50000)⟩⟩, ⟨.polynomial 15, [12, 71, 46, 81, 65, 74, 19], ⟨36, true, (122339/1000000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (122339/1000000)⟩, ⟨267, true, (4887/50000)⟩, ⟨57, true, (102769/500000)⟩, ⟨268, true, (13201/100000)⟩, ⟨236, true, (71707/500000)⟩, ⟨189, true, (11449/100000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨139, true, (210237/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 68, 41, 71, 43, 69, 28], ⟨168, true, (93689/1000000)⟩⟩, ⟨.polynomial 17, [52, 54, 11, 66, 50, 58, 17], ⟨247, true, (127113/1000000)⟩⟩, ⟨.polynomial 18, [49, 55, 38, 67, 14, 59, 18], ⟨257, true, (72777/500000)⟩⟩, ⟨.polynomial 19, [18, 48, 78, 69, 85, 50, 33], ⟨256, true, (71707/500000)⟩⟩, ⟨.polynomial 20, [79, 11, 73, 51, 77, 49, 34], ⟨569, true, (5743/40000)⟩⟩, ⟨.polynomial 21, [75, 12, 73, 50, 74, 48, 35], ⟨689, true, (108253/1000000)⟩⟩, ⟨.polynomial 22, [57, 59, 68, 46, 72, 43, 31], ⟨178, true, (191869/1000000)⟩⟩, ⟨.polynomial 23, [59, 0, 46, 47, 54, 44, 24], ⟨578, true, (96341/1000000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (96341/1000000)⟩, ⟨178, true, (191869/1000000)⟩, ⟨689, true, (108253/1000000)⟩, ⟨569, true, (5743/40000)⟩, ⟨256, true, (71707/500000)⟩, ⟨257, true, (72777/500000)⟩, ⟨247, true, (127113/1000000)⟩, ⟨168, true, (93689/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83, 77, 3], ⟨59, true, (13183/40000)⟩⟩, ⟨.polynomial 25, [79, 78, 3], ⟨89, true, (294253/1000000)⟩⟩, ⟨.polynomial 26, [75, 8, 60], ⟨234, true, (313113/1000000)⟩⟩, ⟨.polynomial 27, [15, 69, 56], ⟨123, true, (164707/500000)⟩⟩, ⟨.polynomial 28, [8, 70, 20], ⟨125, true, (360809/1000000)⟩⟩, ⟨.polynomial 29, [71, 14, 47], ⟨127, true, (14187/50000)⟩⟩, ⟨.polynomial 30, [72, 17, 13], ⟨128, true, (318699/1000000)⟩⟩, ⟨.polynomial 31, [59, 55, 8], ⟨138, true, (377869/1000000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (377869/1000000)⟩, ⟨128, true, (318699/1000000)⟩, ⟨127, true, (14187/50000)⟩, ⟨125, true, (360809/1000000)⟩, ⟨123, true, (164707/500000)⟩, ⟨234, true, (313113/1000000)⟩, ⟨89, true, (294253/1000000)⟩, ⟨59, true, (13183/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57, 38], ⟨268, true, (80399/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [50, 71, 86, 99, 96, 6, 65], ⟨346, true, (150697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [48, 63, 90, 18, 8, 29, 23], ⟨689, true, (144439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [46, 27, 91, 94, 103, 32, 7], ⟨236, true, (152431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [47, 28, 92, 95, 103, 83, 82], ⟨246, true, (45299/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 29, 93, 96, 102, 18, 7], ⟨267, true, (63641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [45, 67, 80, 2, 47, 39], ⟨346, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 68, 81, 3, 84, 72, 33], ⟨468, true, (101551/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (101551/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨267, true, (63641/500000)⟩, ⟨246, true, (45299/200000)⟩, ⟨236, true, (152431/1000000)⟩, ⟨689, true, (144439/1000000)⟩, ⟨346, true, (150697/500000)⟩, ⟨268, true, (80399/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (101551/1000000)⟩, ⟨346, false, (722479/1000000)⟩, ⟨267, true, (63641/500000)⟩, ⟨246, true, (45299/200000)⟩, ⟨236, true, (152431/1000000)⟩, ⟨689, true, (144439/1000000)⟩, ⟨346, true, (150697/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (377869/1000000)⟩, ⟨128, true, (318699/1000000)⟩, ⟨125, true, (360809/1000000)⟩, ⟨123, true, (164707/500000)⟩, ⟨234, true, (313113/1000000)⟩, ⟨59, true, (13183/40000)⟩, ⟨578, true, (96341/1000000)⟩, ⟨178, true, (191869/1000000)⟩, ⟨256, true, (71707/500000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨358, true, (50693/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 20, 30, 33, 34, 36, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 84, 86, 88, 89, 93, 94, 95, 96, 99, 101, 102, 104, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [27, 44, 54, 4, 10, 45], ⟨156, true, (62739/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,8, true⟩, [28, 45, 55, 5, 10, 9], ⟨168, true, (49077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [28, 43, 53, 60, 5, 8, 2], ⟨467, true, (171243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [28, 21, 57, 6, 54, 41, 18], ⟨678, true, (29637/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [5, 1, 46, 52, 73, 72, 71], ⟨27, true, (12923/125000)⟩⟩, ⟨.polynomial 33, [16, 28], ⟨239, true, (240861/1000000)⟩⟩, ⟨.polynomial 34, [66, 65, 11], ⟨89, true, (330439/1000000)⟩⟩, ⟨.polynomial 35, [11, 61, 51], ⟨123, true, (338431/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (338431/1000000)⟩, ⟨89, true, (330439/1000000)⟩, ⟨239, true, (240861/1000000)⟩, ⟨27, true, (12923/125000)⟩, ⟨678, true, (29637/250000)⟩, ⟨467, true, (171243/1000000)⟩, ⟨168, true, (49077/500000)⟩, ⟨156, true, (62739/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 36, [24, 62, 7], ⟨125, true, (90473/250000)⟩⟩, ⟨.polynomial 37, [63, 11, 44], ⟨127, true, (156641/500000)⟩⟩, ⟨.polynomial 38, [64, 17, 8], ⟨128, true, (21997/62500)⟩⟩, ⟨.polynomial 39, [59, 53, 8], ⟨346, true, (357243/1000000)⟩⟩, ⟨.polynomial 40, [54, 53, 8], ⟨368, true, (76137/250000)⟩⟩, ⟨.polynomial 0, [82, 26, 79, 78, 45], ⟨25, true, (53689/250000)⟩⟩, ⟨.polynomial 2, [83, 34, 79, 71, 47], ⟨235, true, (279737/1000000)⟩⟩, ⟨.polynomial 4, [72, 61, 9, 62, 44], ⟨389, true, (154961/1000000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (154961/1000000)⟩, ⟨235, true, (279737/1000000)⟩, ⟨25, true, (53689/250000)⟩, ⟨368, true, (76137/250000)⟩, ⟨346, true, (357243/1000000)⟩, ⟨128, true, (21997/62500)⟩, ⟨127, true, (156641/500000)⟩, ⟨125, true, (90473/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [66, 24, 63, 61, 38], ⟨358, true, (21889/200000)⟩⟩, ⟨.polynomial 42, [29, 36, 73, 64, 39], ⟨248, true, (104653/1000000)⟩⟩, ⟨.polynomial 7, [9, 62, 72, 63, 45], ⟨156, true, (125631/1000000)⟩⟩, ⟨.polynomial 8, [11, 55, 72, 64, 43], ⟨139, true, (8677/40000)⟩⟩, ⟨.polynomial 10, [9, 56, 73, 57, 44], ⟨189, true, (1227/10000)⟩⟩, ⟨.polynomial 11, [13, 84, 65, 7, 75, 86, 52], ⟨236, true, (76293/500000)⟩⟩, ⟨.polynomial 15, [7, 84, 67, 89, 14, 85, 46], ⟨36, true, (4037/31250)⟩⟩, ⟨.polynomial 16, [67, 16, 10, 84, 31, 82, 55], ⟨168, true, (113373/1000000)⟩⟩]
def state7 : List Endpoint := [⟨168, true, (113373/1000000)⟩, ⟨36, true, (4037/31250)⟩, ⟨236, true, (76293/500000)⟩, ⟨189, true, (1227/10000)⟩, ⟨139, true, (8677/40000)⟩, ⟨156, true, (125631/1000000)⟩, ⟨248, true, (104653/1000000)⟩, ⟨358, true, (21889/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [73, 75, 43, 82, 71, 14, 45], ⟨247, true, (65867/500000)⟩⟩, ⟨.polynomial 18, [70, 76, 62, 83, 8, 15, 46], ⟨257, true, (617/4000)⟩⟩, ⟨.polynomial 19, [12, 70, 89, 18, 93, 71, 60], ⟨256, true, (76293/500000)⟩⟩, ⟨.polynomial 20, [90, 7, 86, 72, 40, 71, 61], ⟨569, true, (37911/250000)⟩⟩, ⟨.polynomial 43, [97, 42, 93, 79, 14, 69, 56], ⟨78, true, (103841/1000000)⟩⟩, ⟨.polynomial 22, [78, 80, 85, 70, 21, 67, 58], ⟨178, true, (200243/1000000)⟩⟩, ⟨.polynomial 23, [80, 0, 70, 71, 75, 68, 52], ⟨578, true, (97521/1000000)⟩⟩, ⟨.polynomial 44, [95, 2, 72], ⟨38, true, (289841/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (289841/1000000)⟩, ⟨578, true, (97521/1000000)⟩, ⟨178, true, (200243/1000000)⟩, ⟨78, true, (103841/1000000)⟩, ⟨569, true, (37911/250000)⟩, ⟨256, true, (76293/500000)⟩, ⟨257, true, (617/4000)⟩, ⟨247, true, (65867/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [95, 91, 4], ⟨59, true, (84411/250000)⟩⟩, ⟨.polynomial 26, [91, 8, 81], ⟨234, true, (158867/500000)⟩⟩, ⟨.polynomial 27, [12, 88, 78], ⟨123, true, (169293/500000)⟩⟩, ⟨.polynomial 28, [8, 89, 16], ⟨125, true, (371217/1000000)⟩⟩, ⟨.polynomial 31, [79, 77, 6], ⟨138, true, (386243/1000000)⟩⟩, ⟨.polynomial 32, [24, 63], ⟨268, true, (87761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 82, 100, 15, 31, 22, 17], ⟨689, true, (78259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 20, 101, 102, 108, 24, 4], ⟨236, true, (153919/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (153919/1000000)⟩, ⟨689, true, (78259/500000)⟩, ⟨268, true, (87761/500000)⟩, ⟨138, true, (386243/1000000)⟩, ⟨125, true, (371217/1000000)⟩, ⟨123, true, (169293/500000)⟩, ⟨234, true, (158867/500000)⟩, ⟨59, true, (84411/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (153919/1000000)⟩, ⟨689, true, (78259/500000)⟩, ⟨268, true, (87761/500000)⟩, ⟨138, true, (386243/1000000)⟩, ⟨125, true, (371217/1000000)⟩, ⟨123, true, (169293/500000)⟩, ⟨234, true, (158867/500000)⟩, ⟨59, true, (84411/250000)⟩, ⟨38, true, (289841/1000000)⟩, ⟨578, true, (97521/1000000)⟩, ⟨178, true, (200243/1000000)⟩, ⟨256, true, (76293/500000)⟩, ⟨257, true, (617/4000)⟩, ⟨168, true, (113373/1000000)⟩, ⟨156, true, (125631/1000000)⟩, ⟨248, true, (104653/1000000)⟩, ⟨358, true, (21889/200000)⟩, ⟨346, true, (357243/1000000)⟩, ⟨127, true, (156641/500000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 21, 22, 23, 28, 30, 35, 43, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [34, 14, 65, 66, 19, 12, 18], ⟨267, true, (4379/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [31, 48, 58, 1, 16, 51, 24], ⟨468, true, (25819/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [32, 49, 59, 2, 6, 50], ⟨156, true, (25389/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [32, 47, 57, 64, 23, 20, 1], ⟨467, true, (46053/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [32, 26, 61, 24, 58, 45, 14], ⟨678, true, (15089/125000)⟩⟩, ⟨.polynomial 33, [10, 31], ⟨239, true, (15473/62500)⟩⟩, ⟨.polynomial 34, [69, 68, 7], ⟨89, true, (171259/500000)⟩⟩, ⟨.polynomial 35, [7, 64, 54], ⟨123, true, (339919/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (339919/1000000)⟩, ⟨89, true, (171259/500000)⟩, ⟨239, true, (15473/62500)⟩, ⟨678, true, (15089/125000)⟩, ⟨467, true, (46053/250000)⟩, ⟨156, true, (25389/200000)⟩, ⟨468, true, (25819/250000)⟩, ⟨267, true, (4379/31250)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [19, 65, 5], ⟨125, true, (372531/1000000)⟩⟩, ⟨.polynomial 37, [66, 8, 47], ⟨127, true, (20383/62500)⟩⟩, ⟨.polynomial 38, [67, 12, 23], ⟨128, true, (76379/200000)⟩⟩, ⟨.polynomial 39, [62, 56, 7], ⟨346, true, (92553/250000)⟩⟩, ⟨.polynomial 40, [57, 56, 7], ⟨368, true, (38339/125000)⟩⟩, ⟨.polynomial 0, [84, 20, 82, 81, 48], ⟨25, true, (10783/50000)⟩⟩, ⟨.polynomial 45, [85, 7, 83, 22, 49], ⟨28, true, (135669/1000000)⟩⟩, ⟨.polynomial 2, [86, 31, 83, 75, 51], ⟨235, true, (281071/1000000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (281071/1000000)⟩, ⟨28, true, (135669/1000000)⟩, ⟨25, true, (10783/50000)⟩, ⟨368, true, (38339/125000)⟩, ⟨346, true, (92553/250000)⟩, ⟨128, true, (76379/200000)⟩, ⟨127, true, (20383/62500)⟩, ⟨125, true, (372531/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [76, 65, 10, 66, 48], ⟨389, true, (77953/500000)⟩⟩, ⟨.polynomial 41, [70, 20, 67, 65, 42], ⟨358, true, (177/1600)⟩⟩, ⟨.polynomial 42, [24, 41, 77, 68, 43], ⟨248, true, (105339/1000000)⟩⟩, ⟨.polynomial 7, [10, 66, 76, 67, 49], ⟨156, true, (12713/100000)⟩⟩, ⟨.polynomial 8, [12, 59, 76, 68, 47], ⟨139, true, (217093/1000000)⟩⟩, ⟨.polynomial 10, [10, 60, 77, 61, 48], ⟨189, true, (12607/100000)⟩⟩, ⟨.polynomial 15, [6, 87, 70, 92, 14, 88, 49], ⟨36, true, (64751/500000)⟩⟩, ⟨.polynomial 16, [70, 16, 10, 87, 26, 85, 58], ⟨168, true, (23181/200000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (23181/200000)⟩, ⟨36, true, (64751/500000)⟩, ⟨189, true, (12607/100000)⟩, ⟨139, true, (217093/1000000)⟩, ⟨156, true, (12713/100000)⟩, ⟨248, true, (105339/1000000)⟩, ⟨358, true, (177/1600)⟩, ⟨389, true, (77953/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [76, 78, 47, 85, 74, 14, 48], ⟨247, true, (26693/200000)⟩⟩, ⟨.polynomial 18, [73, 79, 65, 86, 7, 15, 49], ⟨257, true, (78423/500000)⟩⟩, ⟨.polynomial 19, [12, 73, 92, 18, 96, 74, 63], ⟨256, true, (38231/250000)⟩⟩, ⟨.polynomial 20, [93, 6, 89, 75, 34, 74, 64], ⟨569, true, (30561/200000)⟩⟩, ⟨.polynomial 46, [49, 28, 84, 16, 86, 75, 56], ⟨369, true, (10531/62500)⟩⟩, ⟨.polynomial 47, [35, 69, 88, 11, 21, 71, 54], ⟨258, true, (194511/1000000)⟩⟩, ⟨.polynomial 43, [101, 39, 98, 84, 16, 74, 61], ⟨78, true, (52049/500000)⟩⟩, ⟨.polynomial 22, [83, 85, 90, 75, 23, 72, 63], ⟨178, true, (200453/1000000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (200453/1000000)⟩, ⟨78, true, (52049/500000)⟩, ⟨258, true, (194511/1000000)⟩, ⟨369, true, (10531/62500)⟩, ⟨569, true, (30561/200000)⟩, ⟨256, true, (38231/250000)⟩, ⟨257, true, (78423/500000)⟩, ⟨247, true, (26693/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [85, 0, 75, 76, 80, 73, 57], ⟨578, true, (1951/20000)⟩⟩, ⟨.polynomial 48, [10, 95, 4], ⟨39, true, (195499/500000)⟩⟩, ⟨.polynomial 44, [101, 3, 78], ⟨38, true, (145049/500000)⟩⟩, ⟨.polynomial 24, [101, 97, 7], ⟨59, true, (67761/200000)⟩⟩, ⟨.polynomial 26, [97, 11, 87], ⟨234, true, (63893/200000)⟩⟩, ⟨.polynomial 28, [10, 94, 17], ⟨125, true, (186527/500000)⟩⟩, ⟨.polynomial 30, [95, 40, 14], ⟨128, true, (384427/1000000)⟩⟩, ⟨.polynomial 31, [85, 83, 7], ⟨138, true, (386453/1000000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (386453/1000000)⟩, ⟨128, true, (384427/1000000)⟩, ⟨125, true, (186527/500000)⟩, ⟨234, true, (63893/200000)⟩, ⟨59, true, (67761/200000)⟩, ⟨38, true, (145049/500000)⟩, ⟨39, true, (195499/500000)⟩, ⟨578, true, (1951/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨138, true, (386453/1000000)⟩, ⟨128, true, (384427/1000000)⟩, ⟨125, true, (186527/500000)⟩, ⟨234, true, (63893/200000)⟩, ⟨59, true, (67761/200000)⟩, ⟨38, true, (145049/500000)⟩, ⟨39, true, (195499/500000)⟩, ⟨578, true, (1951/20000)⟩, ⟨178, true, (200453/1000000)⟩, ⟨258, true, (194511/1000000)⟩, ⟨369, true, (10531/62500)⟩, ⟨569, true, (30561/200000)⟩, ⟨256, true, (38231/250000)⟩, ⟨257, true, (78423/500000)⟩, ⟨168, true, (23181/200000)⟩, ⟨36, true, (64751/500000)⟩, ⟨189, true, (12607/100000)⟩, ⟨156, true, (12713/100000)⟩, ⟨248, true, (105339/1000000)⟩, ⟨358, true, (177/1600)⟩, ⟨389, true, (77953/500000)⟩, ⟨235, true, (281071/1000000)⟩, ⟨28, true, (135669/1000000)⟩, ⟨346, true, (92553/250000)⟩, ⟨127, true, (20383/62500)⟩, ⟨123, true, (339919/1000000)⟩, ⟨89, true, (171259/500000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 30, 32, 33, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [45, 55, 73, 15, 26, 20, 16], ⟨689, true, (80387/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [43, 18, 74, 75, 80, 22, 26], ⟨236, true, (30859/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [44, 19, 75, 76, 29, 15, 26], ⟨267, true, (4447/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [45, 20, 76, 77, 25, 12, 4], ⟨268, true, (179013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [45, 15, 74, 78, 80, 10], ⟨36, true, (32433/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [43, 60, 70, 3, 23, 63, 36], ⟨468, true, (51697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [44, 61, 71, 4, 8, 62], ⟨156, true, (31801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [44, 59, 69, 76, 35, 30, 1], ⟨467, true, (93531/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (93531/500000)⟩, ⟨156, true, (31801/250000)⟩, ⟨468, true, (51697/500000)⟩, ⟨36, true, (32433/250000)⟩, ⟨268, true, (179013/1000000)⟩, ⟨267, true, (4447/31250)⟩, ⟨236, true, (30859/200000)⟩, ⟨689, true, (80387/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [44, 38, 73, 36, 70, 57, 16], ⟨678, true, (60383/500000)⟩⟩, ⟨.polynomial 33, [34, 43], ⟨239, true, (248543/1000000)⟩⟩, ⟨.polynomial 49, [5, 80, 20], ⟨39, true, (97807/250000)⟩⟩, ⟨.polynomial 34, [82, 81, 10], ⟨89, true, (173387/500000)⟩⟩, ⟨.polynomial 35, [10, 77, 67], ⟨123, true, (68059/200000)⟩⟩, ⟨.polynomial 36, [25, 78, 6], ⟨125, true, (46641/125000)⟩⟩, ⟨.polynomial 37, [79, 11, 60], ⟨127, true, (20519/62500)⟩⟩, ⟨.polynomial 38, [80, 11, 29], ⟨128, true, (193959/500000)⟩⟩]
def state16 : List Endpoint := [⟨128, true, (193959/500000)⟩, ⟨127, true, (20519/62500)⟩, ⟨125, true, (46641/125000)⟩, ⟨123, true, (68059/200000)⟩, ⟨89, true, (173387/500000)⟩, ⟨39, true, (97807/250000)⟩, ⟨239, true, (248543/1000000)⟩, ⟨678, true, (60383/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [75, 69, 8], ⟨346, true, (186531/500000)⟩⟩, ⟨.polynomial 40, [70, 69, 8], ⟨368, true, (153383/500000)⟩⟩, ⟨.polynomial 0, [97, 22, 95, 94, 61], ⟨25, true, (21579/100000)⟩⟩, ⟨.polynomial 45, [98, 7, 96, 24, 62], ⟨28, true, (17029/125000)⟩⟩, ⟨.polynomial 50, [96, 90, 9, 94, 61], ⟨36, true, (25953/200000)⟩⟩, ⟨.polynomial 2, [100, 40, 97, 89, 65], ⟨235, true, (140633/500000)⟩⟩, ⟨.polynomial 4, [90, 79, 12, 80, 62], ⟨389, true, (156043/1000000)⟩⟩, ⟨.polynomial 41, [84, 23, 81, 79, 56], ⟨358, true, (22131/200000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (22131/200000)⟩, ⟨389, true, (156043/1000000)⟩, ⟨235, true, (140633/500000)⟩, ⟨36, true, (25953/200000)⟩, ⟨28, true, (17029/125000)⟩, ⟨25, true, (21579/100000)⟩, ⟨368, true, (153383/500000)⟩, ⟨346, true, (186531/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [27, 55, 91, 82, 57], ⟨248, true, (21119/200000)⟩⟩, ⟨.polynomial 7, [11, 80, 90, 81, 63], ⟨156, true, (63607/500000)⟩⟩, ⟨.polynomial 8, [13, 73, 90, 82, 61], ⟨139, true, (43427/200000)⟩⟩, ⟨.polynomial 10, [11, 74, 91, 75, 62], ⟨189, true, (31687/250000)⟩⟩, ⟨.polynomial 51, [76, 106, 12, 102, 37, 101, 63], ⟨68, true, (46623/500000)⟩⟩, ⟨.polynomial 16, [84, 17, 11, 101, 29, 99, 72], ⟨168, true, (116411/1000000)⟩⟩, ⟨.polynomial 17, [90, 92, 61, 99, 88, 15, 62], ⟨247, true, (66879/500000)⟩⟩, ⟨.polynomial 18, [87, 93, 79, 100, 7, 16, 63], ⟨257, true, (157209/1000000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (157209/1000000)⟩, ⟨247, true, (66879/500000)⟩, ⟨168, true, (116411/1000000)⟩, ⟨68, true, (46623/500000)⟩, ⟨189, true, (31687/250000)⟩, ⟨139, true, (43427/200000)⟩, ⟨156, true, (63607/500000)⟩, ⟨248, true, (21119/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨257, true, (157209/1000000)⟩, ⟨247, true, (66879/500000)⟩, ⟨168, true, (116411/1000000)⟩, ⟨68, true, (46623/500000)⟩, ⟨189, true, (31687/250000)⟩, ⟨139, true, (43427/200000)⟩, ⟨156, true, (63607/500000)⟩, ⟨248, true, (21119/200000)⟩, ⟨358, true, (22131/200000)⟩, ⟨389, true, (156043/1000000)⟩, ⟨235, true, (140633/500000)⟩, ⟨36, true, (25953/200000)⟩, ⟨28, true, (17029/125000)⟩, ⟨25, true, (21579/100000)⟩, ⟨346, true, (186531/500000)⟩, ⟨127, true, (20519/62500)⟩, ⟨123, true, (68059/200000)⟩, ⟨268, true, (179013/1000000)⟩, ⟨236, true, (30859/200000)⟩, ⟨689, true, (80387/500000)⟩, ⟨234, true, (63893/200000)⟩, ⟨59, true, (67761/200000)⟩, ⟨578, true, (1951/20000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 28, 30, 31, 35, 36, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [13, 51, 69, 16, 73, 52, 41], ⟨256, true, (30599/200000)⟩⟩, ⟨.polynomial 20, [70, 6, 67, 53, 22, 52, 42], ⟨569, true, (76487/500000)⟩⟩, ⟨.polynomial 46, [27, 20, 62, 16, 64, 53, 34], ⟨369, true, (21181/125000)⟩⟩, ⟨.polynomial 47, [23, 47, 66, 11, 19, 49, 32], ⟨258, true, (12191/62500)⟩⟩, ⟨.polynomial 43, [78, 26, 75, 62, 17, 52, 39], ⟨78, true, (52059/500000)⟩⟩, ⟨.polynomial 22, [61, 63, 68, 53, 21, 50, 41], ⟨178, true, (100253/500000)⟩⟩, ⟨.polynomial 23, [63, 0, 53, 54, 58, 51, 35], ⟨578, true, (48779/500000)⟩⟩, ⟨.polynomial 48, [18, 73, 4], ⟨39, true, (392213/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (392213/1000000)⟩, ⟨578, true, (48779/500000)⟩, ⟨178, true, (100253/500000)⟩, ⟨78, true, (52059/500000)⟩, ⟨258, true, (12191/62500)⟩, ⟨369, true, (21181/125000)⟩, ⟨569, true, (76487/500000)⟩, ⟨256, true, (30599/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [78, 3, 56], ⟨38, true, (145059/500000)⟩⟩, ⟨.polynomial 24, [78, 75, 7], ⟨59, true, (169487/500000)⟩⟩, ⟨.polynomial 25, [13, 76, 29], ⟨89, true, (17351/50000)⟩⟩, ⟨.polynomial 26, [76, 12, 66], ⟨234, true, (159879/500000)⟩⟩, ⟨.polynomial 28, [11, 73, 18], ⟨125, true, (373209/1000000)⟩⟩, ⟨.polynomial 30, [74, 30, 15], ⟨128, true, (48553/125000)⟩⟩, ⟨.polynomial 31, [64, 62, 8], ⟨138, true, (193253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [56, 66, 83, 26, 4, 24, 19], ⟨689, true, (80957/500000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (80957/500000)⟩, ⟨138, true, (193253/500000)⟩, ⟨128, true, (48553/125000)⟩, ⟨125, true, (373209/1000000)⟩, ⟨234, true, (159879/500000)⟩, ⟨89, true, (17351/50000)⟩, ⟨59, true, (169487/500000)⟩, ⟨38, true, (145059/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [54, 22, 84, 85, 90, 26, 32], ⟨236, true, (247/1600)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [55, 23, 85, 86, 40, 17, 32], ⟨267, true, (71331/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [56, 24, 86, 87, 30, 14, 4], ⟨268, true, (180057/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [56, 17, 85, 88, 90, 11], ⟨36, true, (129903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 71, 81, 3, 27, 74, 47], ⟨468, true, (20687/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [55, 72, 82, 4, 8, 73], ⟨156, true, (63613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [55, 70, 80, 87, 46, 36, 1], ⟨467, true, (187697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [55, 49, 84, 47, 81, 68, 17], ⟨678, true, (6039/50000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (6039/50000)⟩, ⟨467, true, (187697/1000000)⟩, ⟨156, true, (63613/500000)⟩, ⟨468, true, (20687/200000)⟩, ⟨36, true, (129903/1000000)⟩, ⟨268, true, (180057/1000000)⟩, ⟨267, true, (71331/500000)⟩, ⟨236, true, (247/1600)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [40, 54], ⟨239, true, (248817/1000000)⟩⟩, ⟨.polynomial 49, [5, 91, 22], ⟨39, true, (392351/1000000)⟩⟩, ⟨.polynomial 34, [29, 92, 10], ⟨89, true, (1088/3125)⟩⟩, ⟨.polynomial 35, [10, 88, 78], ⟨123, true, (2723/8000)⟩⟩, ⟨.polynomial 36, [27, 89, 6], ⟨125, true, (373221/1000000)⟩⟩, ⟨.polynomial 37, [90, 11, 71], ⟨127, true, (164331/500000)⟩⟩, ⟨.polynomial 38, [91, 11, 32], ⟨128, true, (97367/250000)⟩⟩, ⟨.polynomial 39, [86, 80, 8], ⟨346, true, (373697/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (373697/1000000)⟩, ⟨128, true, (97367/250000)⟩, ⟨127, true, (164331/500000)⟩, ⟨125, true, (373221/1000000)⟩, ⟨123, true, (2723/8000)⟩, ⟨89, true, (1088/3125)⟩, ⟨39, true, (392351/1000000)⟩, ⟨239, true, (248817/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨346, true, (373697/1000000)⟩, ⟨128, true, (97367/250000)⟩, ⟨127, true, (164331/500000)⟩, ⟨125, true, (373221/1000000)⟩, ⟨123, true, (2723/8000)⟩, ⟨89, true, (1088/3125)⟩, ⟨39, true, (392351/1000000)⟩, ⟨239, true, (248817/1000000)⟩, ⟨678, true, (6039/50000)⟩, ⟨268, true, (180057/1000000)⟩, ⟨236, true, (247/1600)⟩, ⟨689, true, (80957/500000)⟩, ⟨138, true, (193253/500000)⟩, ⟨234, true, (159879/500000)⟩, ⟨59, true, (169487/500000)⟩, ⟨38, true, (145059/500000)⟩, ⟨578, true, (48779/500000)⟩, ⟨258, true, (12191/62500)⟩, ⟨358, true, (22131/200000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 16, 17, 20, 22, 23, 25, 28, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [45, 44, 8], ⟨368, true, (15339/50000)⟩⟩, ⟨.polynomial 0, [71, 15, 69, 68, 36], ⟨25, true, (215809/1000000)⟩⟩, ⟨.polynomial 45, [72, 7, 70, 17, 37], ⟨28, true, (68197/500000)⟩⟩, ⟨.polynomial 50, [70, 65, 9, 68, 36], ⟨36, true, (129923/1000000)⟩⟩, ⟨.polynomial 2, [74, 22, 71, 64, 40], ⟨235, true, (281271/1000000)⟩⟩, ⟨.polynomial 4, [65, 54, 12, 55, 37], ⟨389, true, (78041/500000)⟩⟩, ⟨.polynomial 41, [59, 18, 56, 54, 31], ⟨358, true, (55331/500000)⟩⟩, ⟨.polynomial 42, [20, 30, 66, 57, 32], ⟨248, true, (105639/1000000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (105639/1000000)⟩, ⟨358, true, (55331/500000)⟩, ⟨389, true, (78041/500000)⟩, ⟨235, true, (281271/1000000)⟩, ⟨36, true, (129923/1000000)⟩, ⟨28, true, (68197/500000)⟩, ⟨25, true, (215809/1000000)⟩, ⟨368, true, (15339/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [11, 55, 65, 56, 38], ⟨156, true, (127227/1000000)⟩⟩, ⟨.polynomial 8, [13, 48, 65, 57, 36], ⟨139, true, (27143/125000)⟩⟩, ⟨.polynomial 10, [11, 49, 66, 50, 37], ⟨189, true, (63461/500000)⟩⟩, ⟨.polynomial 51, [51, 80, 12, 76, 28, 75, 38], ⟨68, true, (46741/500000)⟩⟩, ⟨.polynomial 16, [59, 17, 11, 75, 24, 74, 47], ⟨168, true, (58287/500000)⟩⟩, ⟨.polynomial 17, [65, 67, 36, 74, 63, 15, 37], ⟨247, true, (66903/500000)⟩⟩, ⟨.polynomial 18, [62, 68, 54, 75, 7, 16, 38], ⟨257, true, (15727/100000)⟩⟩, ⟨.polynomial 19, [13, 62, 80, 19, 84, 63, 52], ⟨256, true, (153009/1000000)⟩⟩]
def state24 : List Endpoint := [⟨256, true, (153009/1000000)⟩, ⟨257, true, (15727/100000)⟩, ⟨247, true, (66903/500000)⟩, ⟨168, true, (58287/500000)⟩, ⟨68, true, (46741/500000)⟩, ⟨189, true, (63461/500000)⟩, ⟨139, true, (27143/125000)⟩, ⟨156, true, (127227/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [81, 6, 78, 64, 30, 63, 53], ⟨569, true, (152999/1000000)⟩⟩, ⟨.polynomial 46, [38, 27, 73, 17, 75, 64, 45], ⟨369, true, (169659/1000000)⟩⟩, ⟨.polynomial 47, [31, 58, 77, 11, 22, 60, 43], ⟨258, true, (195151/1000000)⟩⟩, ⟨.polynomial 43, [89, 35, 86, 73, 17, 63, 50], ⟨78, true, (104121/1000000)⟩⟩, ⟨.polynomial 22, [72, 74, 79, 64, 24, 61, 52], ⟨178, true, (200517/1000000)⟩⟩, ⟨.polynomial 23, [74, 0, 64, 65, 69, 62, 46], ⟨578, true, (97559/1000000)⟩⟩, ⟨.polynomial 48, [18, 84, 4], ⟨39, true, (196291/500000)⟩⟩, ⟨.polynomial 44, [89, 3, 67], ⟨38, true, (290121/1000000)⟩⟩]
def state25 : List Endpoint := [⟨38, true, (290121/1000000)⟩, ⟨39, true, (196291/500000)⟩, ⟨578, true, (97559/1000000)⟩, ⟨178, true, (200517/1000000)⟩, ⟨78, true, (104121/1000000)⟩, ⟨258, true, (195151/1000000)⟩, ⟨369, true, (169659/1000000)⟩, ⟨569, true, (152999/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [89, 86, 7], ⟨59, true, (338999/1000000)⟩⟩, ⟨.polynomial 25, [13, 87, 36], ⟨89, true, (87099/250000)⟩⟩, ⟨.polynomial 26, [87, 12, 77], ⟨234, true, (159903/500000)⟩⟩, ⟨.polynomial 28, [11, 84, 18], ⟨125, true, (93309/250000)⟩⟩, ⟨.polynomial 30, [85, 37, 15], ⟨128, true, (389631/1000000)⟩⟩, ⟨.polynomial 31, [75, 73, 8], ⟨138, true, (386517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 77, 94, 26, 4, 24, 19], ⟨689, true, (162239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 22, 95, 96, 101, 26, 35], ⟨236, true, (154387/1000000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (154387/1000000)⟩, ⟨689, true, (162239/1000000)⟩, ⟨138, true, (386517/1000000)⟩, ⟨128, true, (389631/1000000)⟩, ⟨125, true, (93309/250000)⟩, ⟨234, true, (159903/500000)⟩, ⟨89, true, (87099/250000)⟩, ⟨59, true, (338999/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 23, 96, 97, 51, 17, 34], ⟨267, true, (142721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [67, 24, 97, 98, 30, 14, 4], ⟨268, true, (180357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [67, 17, 96, 99, 101, 11], ⟨36, true, (25991/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 82, 92, 3, 27, 85, 58], ⟨468, true, (103441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [66, 83, 93, 4, 8, 84], ⟨156, true, (127229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [66, 81, 91, 98, 57, 37, 1], ⟨467, true, (187837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [66, 60, 95, 58, 92, 79, 17], ⟨678, true, (120783/1000000)⟩⟩, ⟨.polynomial 33, [43, 65], ⟨239, true, (62219/250000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (62219/250000)⟩, ⟨678, true, (120783/1000000)⟩, ⟨467, true, (187837/1000000)⟩, ⟨156, true, (127229/1000000)⟩, ⟨468, true, (103441/1000000)⟩, ⟨36, true, (25991/200000)⟩, ⟨268, true, (180357/1000000)⟩, ⟨267, true, (142721/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨239, true, (62219/250000)⟩, ⟨678, true, (120783/1000000)⟩, ⟨467, true, (187837/1000000)⟩, ⟨156, true, (127229/1000000)⟩, ⟨36, true, (25991/200000)⟩, ⟨268, true, (180357/1000000)⟩, ⟨267, true, (142721/1000000)⟩, ⟨236, true, (154387/1000000)⟩, ⟨689, true, (162239/1000000)⟩, ⟨138, true, (386517/1000000)⟩, ⟨234, true, (159903/500000)⟩, ⟨59, true, (338999/1000000)⟩, ⟨38, true, (290121/1000000)⟩, ⟨578, true, (97559/1000000)⟩, ⟨258, true, (195151/1000000)⟩, ⟨369, true, (169659/1000000)⟩, ⟨256, true, (153009/1000000)⟩, ⟨168, true, (58287/500000)⟩, ⟨68, true, (46741/500000)⟩, ⟨358, true, (55331/500000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 15, 16, 18, 21, 22, 24, 27, 28, 33, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [4, 61, 15], ⟨39, true, (196307/500000)⟩⟩, ⟨.polynomial 34, [19, 62, 9], ⟨89, true, (348721/1000000)⟩⟩, ⟨.polynomial 35, [9, 58, 48], ⟨123, true, (340387/1000000)⟩⟩, ⟨.polynomial 36, [19, 59, 6], ⟨125, true, (186619/500000)⟩⟩, ⟨.polynomial 37, [60, 10, 42], ⟨127, true, (328721/1000000)⟩⟩, ⟨.polynomial 38, [61, 10, 22], ⟨128, true, (389931/1000000)⟩⟩, ⟨.polynomial 39, [56, 50, 8], ⟨346, true, (373837/1000000)⟩⟩, ⟨.polynomial 40, [51, 50, 8], ⟨368, true, (306783/1000000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (306783/1000000)⟩, ⟨346, true, (373837/1000000)⟩, ⟨128, true, (389931/1000000)⟩, ⟨127, true, (328721/1000000)⟩, ⟨125, true, (186619/500000)⟩, ⟨123, true, (340387/1000000)⟩, ⟨89, true, (348721/1000000)⟩, ⟨39, true, (196307/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [77, 19, 75, 74, 43], ⟨25, true, (215811/1000000)⟩⟩, ⟨.polynomial 45, [78, 7, 76, 21, 44], ⟨28, true, (68229/500000)⟩⟩, ⟨.polynomial 50, [76, 71, 9, 74, 43], ⟨36, true, (3249/25000)⟩⟩, ⟨.polynomial 2, [80, 30, 77, 70, 47], ⟨235, true, (35159/125000)⟩⟩, ⟨.polynomial 4, [71, 60, 12, 61, 44], ⟨389, true, (15609/100000)⟩⟩, ⟨.polynomial 41, [65, 22, 62, 60, 39], ⟨358, true, (13833/125000)⟩⟩, ⟨.polynomial 42, [24, 38, 72, 63, 40], ⟨248, true, (52823/500000)⟩⟩, ⟨.polynomial 7, [11, 61, 71, 62, 45], ⟨156, true, (12723/100000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (12723/100000)⟩, ⟨248, true, (52823/500000)⟩, ⟨358, true, (13833/125000)⟩, ⟨389, true, (15609/100000)⟩, ⟨235, true, (35159/125000)⟩, ⟨36, true, (3249/25000)⟩, ⟨28, true, (68229/500000)⟩, ⟨25, true, (215811/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [13, 55, 71, 63, 43], ⟨139, true, (43429/200000)⟩⟩, ⟨.polynomial 10, [11, 56, 72, 57, 44], ⟨189, true, (63487/500000)⟩⟩, ⟨.polynomial 51, [58, 86, 12, 82, 32, 81, 45], ⟨68, true, (18709/200000)⟩⟩, ⟨.polynomial 16, [65, 17, 11, 81, 28, 80, 54], ⟨168, true, (58319/500000)⟩⟩, ⟨.polynomial 17, [71, 73, 44, 80, 69, 15, 45], ⟨247, true, (66907/500000)⟩⟩, ⟨.polynomial 18, [68, 74, 61, 81, 7, 16, 46], ⟨257, true, (983/6250)⟩⟩, ⟨.polynomial 20, [86, 5, 83, 69, 33, 68, 59], ⟨569, true, (153003/1000000)⟩⟩, ⟨.polynomial 46, [45, 30, 78, 16, 80, 69, 51], ⟨369, true, (33941/200000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (33941/200000)⟩, ⟨569, true, (153003/1000000)⟩, ⟨257, true, (983/6250)⟩, ⟨247, true, (66907/500000)⟩, ⟨168, true, (58319/500000)⟩, ⟨68, true, (18709/200000)⟩, ⟨189, true, (63487/500000)⟩, ⟨139, true, (43429/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [34, 64, 82, 10, 21, 66, 50], ⟨258, true, (195167/1000000)⟩⟩, ⟨.polynomial 43, [94, 38, 91, 78, 16, 68, 56], ⟨78, true, (52061/500000)⟩⟩, ⟨.polynomial 22, [77, 79, 84, 69, 23, 67, 58], ⟨178, true, (200519/1000000)⟩⟩, ⟨.polynomial 48, [16, 88, 3], ⟨39, true, (78533/200000)⟩⟩, ⟨.polynomial 44, [93, 2, 71], ⟨38, true, (145061/500000)⟩⟩, ⟨.polynomial 24, [93, 90, 6], ⟨59, true, (339003/1000000)⟩⟩, ⟨.polynomial 25, [11, 91, 38], ⟨89, true, (21799/62500)⟩⟩, ⟨.polynomial 26, [91, 10, 81], ⟨234, true, (159907/500000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (159907/500000)⟩, ⟨89, true, (21799/62500)⟩, ⟨59, true, (339003/1000000)⟩, ⟨38, true, (145061/500000)⟩, ⟨39, true, (78533/200000)⟩, ⟨178, true, (200519/1000000)⟩, ⟨78, true, (52061/500000)⟩, ⟨258, true, (195167/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨234, true, (159907/500000)⟩, ⟨89, true, (21799/62500)⟩, ⟨59, true, (339003/1000000)⟩, ⟨38, true, (145061/500000)⟩, ⟨39, true, (78533/200000)⟩, ⟨178, true, (200519/1000000)⟩, ⟨78, true, (52061/500000)⟩, ⟨258, true, (195167/1000000)⟩, ⟨369, true, (33941/200000)⟩, ⟨569, true, (153003/1000000)⟩, ⟨257, true, (983/6250)⟩, ⟨168, true, (58319/500000)⟩, ⟨68, true, (18709/200000)⟩, ⟨189, true, (63487/500000)⟩, ⟨156, true, (12723/100000)⟩, ⟨248, true, (52823/500000)⟩, ⟨358, true, (13833/125000)⟩, ⟨389, true, (15609/100000)⟩, ⟨235, true, (35159/125000)⟩, ⟨36, true, (3249/25000)⟩, ⟨28, true, (68229/500000)⟩, ⟨346, true, (373837/1000000)⟩, ⟨127, true, (328721/1000000)⟩, ⟨123, true, (340387/1000000)⟩, ⟨268, true, (180357/1000000)⟩, ⟨27, true, (12923/125000)⟩, ⟨246, true, (45299/200000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨146, true, (76277/500000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 27, 29, 37, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [56, 24, 11], ⟨128, true, (77999/200000)⟩⟩, ⟨.polynomial 31, [48, 46, 6], ⟨138, true, (386519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [41, 50, 65, 21, 3, 19, 15], ⟨689, true, (40583/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 17, 66, 67, 71, 21, 26], ⟨236, true, (154389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 18, 67, 68, 29, 14, 26], ⟨267, true, (142731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [42, 19, 68, 69, 25, 12, 4], ⟨268, true, (22557/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [42, 15, 67, 70, 71, 10], ⟨36, true, (129967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [42, 55, 63, 3, 22, 57, 36], ⟨468, true, (103443/1000000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (103443/1000000)⟩, ⟨36, true, (129967/1000000)⟩, ⟨268, true, (22557/125000)⟩, ⟨267, true, (142731/1000000)⟩, ⟨236, true, (154389/1000000)⟩, ⟨689, true, (40583/250000)⟩, ⟨138, true, (386519/1000000)⟩, ⟨128, true, (77999/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,8), 7, 4,6, false⟩, [42, 53, 61, 68, 34, 29, 0], ⟨467, true, (46967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,8, false⟩, [42, 37, 65, 35, 62, 52, 14], ⟨678, true, (7549/62500)⟩⟩, ⟨.polynomial 49, [3, 71, 18], ⟨39, true, (12271/31250)⟩⟩, ⟨.polynomial 34, [23, 72, 8], ⟨89, true, (348877/1000000)⟩⟩, ⟨.polynomial 35, [8, 68, 60], ⟨123, true, (340389/1000000)⟩⟩, ⟨.polynomial 37, [69, 8, 53], ⟨127, true, (328731/1000000)⟩⟩, ⟨.polynomial 39, [65, 60, 5], ⟨346, true, (93467/250000)⟩⟩, ⟨.polynomial 40, [61, 60, 5], ⟨368, true, (9587/31250)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (9587/31250)⟩, ⟨346, true, (93467/250000)⟩, ⟨127, true, (328731/1000000)⟩, ⟨123, true, (340389/1000000)⟩, ⟨89, true, (348877/1000000)⟩, ⟨39, true, (12271/31250)⟩, ⟨678, true, (7549/62500)⟩, ⟨467, true, (46967/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨368, true, (9587/31250)⟩, ⟨346, true, (93467/250000)⟩, ⟨127, true, (328731/1000000)⟩, ⟨123, true, (340389/1000000)⟩, ⟨89, true, (348877/1000000)⟩, ⟨39, true, (12271/31250)⟩, ⟨678, true, (7549/62500)⟩, ⟨268, true, (22557/125000)⟩, ⟨236, true, (154389/1000000)⟩, ⟨138, true, (386519/1000000)⟩, ⟨234, true, (159907/500000)⟩, ⟨59, true, (339003/1000000)⟩, ⟨38, true, (145061/500000)⟩, ⟨78, true, (52061/500000)⟩, ⟨156, true, (12723/100000)⟩, ⟨358, true, (13833/125000)⟩, ⟨149, true, (103437/1000000)⟩, ⟨148, true, (5201/40000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 19, 22, 30, 32, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [52, 4, 50, 12, 25], ⟨28, true, (5459/40000)⟩⟩, ⟨.polynomial 50, [50, 46, 6, 49, 24], ⟨36, true, (8123/62500)⟩⟩, ⟨.polynomial 8, [5, 30, 41, 36, 22], ⟨139, true, (108573/500000)⟩⟩, ⟨.polynomial 16, [36, 7, 3, 49, 12, 48, 28], ⟨168, true, (7291/62500)⟩⟩, ⟨.polynomial 17, [40, 41, 21, 48, 39, 6, 22], ⟨247, true, (16727/125000)⟩⟩, ⟨.polynomial 20, [53, 2, 50, 39, 16, 38, 31], ⟨569, true, (38251/250000)⟩⟩, ⟨.polynomial 46, [22, 14, 45, 7, 47, 39, 27], ⟨369, true, (33943/200000)⟩⟩, ⟨.polynomial 47, [17, 36, 49, 22, 10, 38, 26], ⟨258, true, (195169/1000000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (195169/1000000)⟩, ⟨369, true, (33943/200000)⟩, ⟨569, true, (38251/250000)⟩, ⟨247, true, (16727/125000)⟩, ⟨168, true, (7291/62500)⟩, ⟨139, true, (108573/500000)⟩, ⟨36, true, (8123/62500)⟩, ⟨28, true, (5459/40000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [6, 53, 1], ⟨39, true, (392683/1000000)⟩⟩, ⟨.polynomial 24, [57, 54, 3], ⟨59, true, (84751/250000)⟩⟩, ⟨.polynomial 30, [50, 17, 6], ⟨128, true, (12191/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [35, 25, 58, 59, 10, 3, 0], ⟨268, true, (36097/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [35, 6, 57, 60, 61, 3], ⟨36, true, (12997/100000)⟩⟩, ⟨.polynomial 38, [53, 1, 9], ⟨128, true, (390141/1000000)⟩⟩, ⟨.polynomial 51, [43, 65, 0, 62, 6, 61, 34], ⟨68, true, (9357/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 7, 0,6, true⟩, [37, 47, 52, 59, 66, 2, 0], ⟨67, true, (20211/200000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (20211/200000)⟩, ⟨68, true, (9357/100000)⟩, ⟨128, true, (390141/1000000)⟩, ⟨36, true, (12997/100000)⟩, ⟨268, true, (36097/200000)⟩, ⟨128, true, (12191/31250)⟩, ⟨59, true, (84751/250000)⟩, ⟨39, true, (392683/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (20211/200000)⟩, ⟨59, true, (84751/250000)⟩, ⟨247, true, (16727/125000)⟩, ⟨678, true, (7549/62500)⟩, ⟨38, true, (145061/500000)⟩, ⟨78, true, (52061/500000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 6, 11, 22, 28, 29, 43, 44, 46, 47, 48, 49, 51, 53, 54, 55, 56, 59, 60, 61, 63, 64, 66, 68] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [20, 0, 6], ⟨17, true, (57411/200000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (57411/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-145061/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-84751/250000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-57411/200000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-7549/62500),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-52061/500000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-16727/125000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (145061/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((145061/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (84751/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((84751/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (57411/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((57411/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (7549/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((7549/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have he := hb (⟨78, true, (52061/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((52061/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (16727/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((16727/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by simpa [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((74151/500000),(21049/62500)), ((52323/250000),(3403/12500)), ((351213/500000),(382687/500000)), ((656009/1000000),(382687/500000)), ((656009/1000000),(382687/500000)), ((656009/1000000),(819637/1000000)), ((163163/1000000),(177/625)), ((79539/200000),(112811/200000)), ((62999/125000),(382687/500000)), ((73537/500000),(83293/250000)), ((463843/500000),1), ((125431/250000),(70721/125000)), ((280487/1000000),(367341/1000000)), ((173829/200000),1)]

def box0 : Box := [((31/251),(232729/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((702049/1000000),1), ((370523/1000000),(31657/55000)), ((192293/1000000),(244861/500000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(134429/1000000)⟩, ⟨1,12,false,(244861/500000)⟩, ⟨2,1,false,(48971/125000)⟩, ⟨2,2,true,(76029/125000)⟩, ⟨2,11,true,(370523/1000000)⟩, ⟨3,12,true,(192293/1000000)⟩, ⟨4,2,false,(204049/250000)⟩, ⟨4,3,true,(151977/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((22613/40000),(428813/500000)), ((63341/500000),(3717/10000)), ((88279/250000),(610571/1000000)), ((603/1600),(842851/1000000)), ((134259/1000000),(514237/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((192293/1000000),(244861/500000)), ((774177/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(879949/1000000)⟩, ⟨5,4,false,(1691/2000)⟩, ⟨6,5,false,(428813/500000)⟩, ⟨6,13,true,(774177/1000000)⟩, ⟨7,6,true,(63341/500000)⟩, ⟨8,6,false,(3717/10000)⟩, ⟨8,7,false,(610571/1000000)⟩, ⟨9,9,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(412561/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((22613/40000),(428813/500000)), ((63341/500000),(181869/500000)), ((14593/40000),(610571/1000000)), ((102609/250000),(204049/250000)), ((134259/1000000),(111361/250000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((192293/1000000),(244861/500000)), ((774177/1000000),1)]
def cutGroup2 : List Cut := [⟨10,8,false,(204049/250000)⟩, ⟨11,8,true,(391019/1000000)⟩, ⟨12,9,false,(115419/250000)⟩, ⟨13,0,false,(412561/1000000)⟩, ⟨13,6,false,(181869/500000)⟩, ⟨13,7,true,(14593/40000)⟩, ⟨14,9,false,(111361/250000)⟩, ⟨15,8,true,(102609/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134259/1000000),(412561/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(428813/500000)), ((529671/1000000),(204049/250000)), ((151977/250000),(428813/500000)), ((133151/1000000),(22411/62500)), ((14593/40000),(610571/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((192293/1000000),(244861/500000)), ((774177/1000000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(133151/1000000)⟩, ⟨17,6,false,(22411/62500)⟩, ⟨18,8,true,(461527/1000000)⟩, ⟨18,9,false,(12629/31250)⟩, ⟨19,3,false,(428813/500000)⟩, ⟨19,5,true,(151977/250000)⟩, ⟨20,4,false,(204049/250000)⟩, ⟨21,0,true,(134259/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(40921/100000)), ((130077/1000000),(48971/125000)), ((76029/125000),(202269/250000)), ((151977/250000),(202269/250000)), ((151977/250000),(202269/250000)), ((151977/250000),(424609/500000)), ((133151/1000000),(22411/62500)), ((14593/40000),(610571/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((192293/1000000),(244861/500000)), ((774177/1000000),1)]
def cutGroup4 : List Cut := [⟨22,2,false,(202269/250000)⟩, ⟨23,4,false,(202269/250000)⟩, ⟨24,3,false,(424609/500000)⟩, ⟨25,5,false,(424609/500000)⟩, ⟨26,1,true,(130077/1000000)⟩, ⟨27,3,false,(202269/250000)⟩, ⟨27,4,true,(151977/250000)⟩, ⟨28,0,false,(40921/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((68483/500000),(40921/100000)), ((133043/1000000),(6487/20000)), ((617769/1000000),(202269/250000)), ((151977/250000),(202269/250000)), ((151977/250000),(202269/250000)), ((151977/250000),(424609/500000)), ((133151/1000000),(22411/62500)), ((14593/40000),(610571/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((879949/1000000),1), ((412701/1000000),(31657/55000)), ((249749/1000000),(26017/62500)), ((774177/1000000),1)]
def cutGroup5 : List Cut := [⟨29,1,false,(357611/1000000)⟩, ⟨30,0,true,(68483/500000)⟩, ⟨31,1,true,(133043/1000000)⟩, ⟨1,12,false,(26017/62500)⟩, ⟨2,1,false,(6487/20000)⟩, ⟨2,2,true,(617769/1000000)⟩, ⟨2,11,true,(412701/1000000)⟩, ⟨3,12,true,(249749/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((68483/500000),(40921/100000)), ((133043/1000000),(6487/20000)), ((617769/1000000),(382687/500000)), ((656009/1000000),(202269/250000)), ((151977/250000),(400103/500000)), ((151977/250000),(16621/20000)), ((133989/1000000),(22411/62500)), ((14593/40000),(610571/1000000)), ((461527/1000000),(204049/250000)), ((134259/1000000),(12629/31250)), ((463843/500000),1), ((412701/1000000),(70721/125000)), ((249749/1000000),(26017/62500)), ((423251/500000),1)]
def cutGroup6 : List Cut := [⟨4,2,false,(382687/500000)⟩, ⟨4,3,true,(656009/1000000)⟩, ⟨4,10,true,(463843/500000)⟩, ⟨4,11,false,(70721/125000)⟩, ⟨5,4,false,(400103/500000)⟩, ⟨6,5,false,(16621/20000)⟩, ⟨6,13,true,(423251/500000)⟩, ⟨7,6,true,(133989/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((68483/500000),(21049/62500)), ((133043/1000000),(6487/20000)), ((617769/1000000),(382687/500000)), ((656009/1000000),(202269/250000)), ((151977/250000),(400103/500000)), ((151977/250000),(16621/20000)), ((133989/1000000),(144119/500000)), ((79539/200000),(112811/200000)), ((461527/1000000),(382687/500000)), ((73537/500000),(12629/31250)), ((463843/500000),1), ((412701/1000000),(70721/125000)), ((249749/1000000),(26017/62500)), ((423251/500000),1)]
def cutGroup7 : List Cut := [⟨8,6,false,(158737/500000)⟩, ⟨8,7,false,(112811/200000)⟩, ⟨9,9,true,(73537/500000)⟩, ⟨32,8,false,(384891/500000)⟩, ⟨10,8,false,(382687/500000)⟩, ⟨13,0,false,(21049/62500)⟩, ⟨13,6,false,(144119/500000)⟩, ⟨13,7,true,(79539/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((73537/500000),(21049/62500)), ((133043/1000000),(6487/20000)), ((617769/1000000),(382687/500000)), ((656009/1000000),(202269/250000)), ((151977/250000),(382687/500000)), ((656009/1000000),(819637/1000000)), ((163163/1000000),(177/625)), ((79539/200000),(112811/200000)), ((62999/125000),(382687/500000)), ((73537/500000),(83293/250000)), ((463843/500000),1), ((412701/1000000),(70721/125000)), ((249749/1000000),(26017/62500)), ((423251/500000),1)]
def cutGroup8 : List Cut := [⟨33,6,true,(163163/1000000)⟩, ⟨17,6,false,(177/625)⟩, ⟨18,8,true,(62999/125000)⟩, ⟨18,9,false,(83293/250000)⟩, ⟨19,5,true,(656009/1000000)⟩, ⟨20,4,false,(382687/500000)⟩, ⟨21,0,true,(73537/500000)⟩, ⟨25,5,false,(819637/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((74151/500000),(21049/62500)), ((52323/250000),(57369/200000)), ((656009/1000000),(382687/500000)), ((656009/1000000),(382687/500000)), ((656009/1000000),(382687/500000)), ((656009/1000000),(819637/1000000)), ((163163/1000000),(177/625)), ((79539/200000),(112811/200000)), ((62999/125000),(382687/500000)), ((73537/500000),(83293/250000)), ((463843/500000),1), ((412701/1000000),(70721/125000)), ((249749/1000000),(367341/1000000)), ((423251/500000),1)]
def cutGroup9 : List Cut := [⟨26,1,true,(138277/1000000)⟩, ⟨27,3,false,(382687/500000)⟩, ⟨27,4,true,(656009/1000000)⟩, ⟨29,1,false,(57369/200000)⟩, ⟨34,2,true,(656009/1000000)⟩, ⟨30,0,true,(74151/500000)⟩, ⟨31,1,true,(52323/250000)⟩, ⟨1,12,false,(367341/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨1,13,true,(173829/200000)⟩, ⟨2,1,false,(3403/12500)⟩, ⟨2,2,true,(351213/500000)⟩, ⟨2,11,true,(125431/250000)⟩, ⟨3,12,true,(280487/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor4.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor4 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact coordinate_false p hbox hs hstate36


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds true (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmmmp
