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

/-! The scalar contradiction of the HA/CR route Rpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (2,7,8) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨168, false, (84237837781/173252750000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (159298839/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (84237837781/173252750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((84237837781/173252750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (159298839/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((159298839/251000000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,2,8) true (2844888339049/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2844888339049/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (82676910341909/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((82676910341909/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(-1,[25, 16]), (-1,[12, 56]), (1,[26, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(-1,[124, 278]), (-1,[247, 128]), (1,[248, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,6,7⟩
def clause : Clause := [[(1,[12, 167]), (-1,[16, 127]), (-1,[17, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 3 6 9
def clause : Clause := [[(-1,[36, 129]), (1,[369, 12]), (-1,[69, 123]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (-1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 7 8
def clause : Clause := [[(-1,[27, 148]), (-1,[278, 14]), (-1,[78, 124]), (1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 2 3 4
def clause : Clause := [[(-1,[23, 147]), (-1,[234, 17]), (1,[34, 127]), (-1,[24, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(1,[24, 789]), (-1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (9,4,3,2,0) false (1868689/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1868689/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(1,[12, 168]), (-1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 4 0 5 1 8
def clause : Clause := [[(-1,[15, 248]), (-1,[158, 24]), (-1,[18, 245]), (1,[58, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (-1,[129]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (1,[268, 578]), (-1,[278, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 6 0 2 1 8
def clause : Clause := [[(-1,[12, 568]), (-1,[128, 56]), (1,[18, 256]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (1,[168, 29]), (-1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (-1,[128, 169]), (1,[129, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (-1,[268, 169]), (1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 9 4 3 2 0 false (107/200) (66/125) (38/125) (1868689/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,4,3) false (107/200) (14371386680651/50200000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (9,4,3) false (14371386680651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 9 4 3 true
              [(-1,[13]), (-1,[2, 3]), (1,[3, 12]), (1,[2, 13])] ((-14371386680651/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 63, 45], ⟨26, false, (168153/1000000)⟩⟩, ⟨.polynomial 0, [24, 75, 46], ⟨16, false, (168153/1000000)⟩⟩, ⟨.polynomial 1, [23, 76, 60], ⟨269, false, (150663/500000)⟩⟩, ⟨.polynomial 2, [19, 67, 66], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 3, [80, 69, 79, 74, 23], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 4, [0, 68, 80, 69, 4], ⟨15, true, (149943/500000)⟩⟩, ⟨.polynomial 5, [1, 64, 77, 70, 5], ⟨59, true, (149943/500000)⟩⟩, ⟨.polynomial 6, [77, 70, 76, 71, 23], ⟨36, true, (2279/20000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (2279/20000)⟩, ⟨59, true, (149943/500000)⟩, ⟨15, true, (149943/500000)⟩, ⟨25, true, (32903/125000)⟩, ⟨156, false, (47399/100000)⟩, ⟨269, false, (150663/500000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [84, 59, 83, 64, 32], ⟨123, true, (97799/500000)⟩⟩, ⟨.polynomial 8, [85, 57, 80, 65, 33], ⟨239, true, (20173/125000)⟩⟩, ⟨.polynomial 9, [85, 59, 82, 61, 16], ⟨24, true, (137543/500000)⟩⟩, ⟨.polynomial 9, [86, 60, 83, 62, 35], ⟨128, true, (175239/500000)⟩⟩, ⟨.polynomial 10, [63, 55, 62, 0, 21], ⟨127, true, (31671/250000)⟩⟩, ⟨.polynomial 11, [54, 44, 52, 46, 17], ⟨148, true, (5201/40000)⟩⟩, ⟨.polynomial 12, [83, 59, 77, 5, 37], ⟨136, true, (31157/250000)⟩⟩, ⟨.polynomial 13, [82, 60, 78, 66, 38], ⟨146, true, (43463/200000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (43463/200000)⟩, ⟨136, true, (31157/250000)⟩, ⟨148, true, (5201/40000)⟩, ⟨127, true, (31671/250000)⟩, ⟨128, true, (175239/500000)⟩, ⟨24, true, (137543/500000)⟩, ⟨239, true, (20173/125000)⟩, ⟨123, true, (97799/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [10, 61, 79, 63, 39], ⟨156, true, (171479/1000000)⟩⟩, ⟨.polynomial 15, [80, 4, 79, 62, 40], ⟨167, true, (26633/250000)⟩⟩, ⟨.polynomial 16, [69, 44, 63, 48, 19], ⟨129, true, (113999/1000000)⟩⟩, ⟨.polynomial 17, [56, 45, 4, 46, 15], ⟨139, true, (128377/1000000)⟩⟩, ⟨.polynomial 18, [83, 64, 79, 65, 19], ⟨168, true, (205741/1000000)⟩⟩, ⟨.polynomial 19, [95, 47, 79, 66, 19], ⟨269, true, (10287/100000)⟩⟩, ⟨.polynomial 20, [81, 0, 80, 66, 21], ⟨689, true, (211199/1000000)⟩⟩, ⟨.polynomial 21, [75, 86, 56, 97, 74, 87, 31], ⟨46, true, (95183/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (95183/1000000)⟩, ⟨689, true, (211199/1000000)⟩, ⟨269, true, (10287/100000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨139, true, (128377/1000000)⟩, ⟨129, true, (113999/1000000)⟩, ⟨167, true, (26633/250000)⟩, ⟨156, true, (171479/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [52, 98, 12, 88, 70, 87, 32], ⟨68, true, (98541/1000000)⟩⟩, ⟨.polynomial 23, [80, 86, 62, 96, 16, 18, 33], ⟨39, true, (140611/500000)⟩⟩, ⟨.polynomial 24, [18, 7, 84, 17, 0, 71, 49], ⟨369, true, (40473/250000)⟩⟩, ⟨.polynomial 25, [3, 8, 85, 78, 93, 72, 50], ⟨469, true, (123977/500000)⟩⟩, ⟨.polynomial 26, [92, 9, 86, 75, 21, 73, 51], ⟨569, true, (40283/200000)⟩⟩, ⟨.polynomial 27, [67, 102, 95, 83, 3, 79, 49], ⟨279, true, (95339/1000000)⟩⟩, ⟨.polynomial 28, [73, 99, 87, 21, 102, 65, 32], ⟨27, true, (101571/1000000)⟩⟩, ⟨.polynomial 29, [83, 66, 63, 22, 81, 68, 34], ⟨257, true, (95381/1000000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (95381/1000000)⟩, ⟨27, true, (101571/1000000)⟩, ⟨279, true, (95339/1000000)⟩, ⟨569, true, (40283/200000)⟩, ⟨469, true, (123977/500000)⟩, ⟨369, true, (40473/250000)⟩, ⟨39, true, (140611/500000)⟩, ⟨68, true, (98541/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [1, 18, 75, 99, 89, 83, 54], ⟨147, true, (174323/1000000)⟩⟩, ⟨.polynomial 31, [109, 0, 89, 95, 22, 68, 53], ⟨127, true, (28977/200000)⟩⟩, ⟨.polynomial 32, [85, 91, 101, 77, 109, 63, 58], ⟨178, true, (39053/250000)⟩⟩, ⟨.polynomial 33, [83, 92, 101, 78, 106, 64, 59], ⟨789, true, (60999/500000)⟩⟩, ⟨.polynomial 34, [78, 93, 104, 70, 106, 65, 56], ⟨578, true, (93193/1000000)⟩⟩, ⟨.polynomial 35, [111, 95, 15], ⟨29, true, (28887/100000)⟩⟩, ⟨.polynomial 36, [7, 95, 81], ⟨28, true, (287571/1000000)⟩⟩, ⟨.polynomial 37, [31, 97, 12], ⟨39, true, (184421/500000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (184421/500000)⟩, ⟨28, true, (287571/1000000)⟩, ⟨29, true, (28887/100000)⟩, ⟨578, true, (93193/1000000)⟩, ⟨789, true, (60999/500000)⟩, ⟨178, true, (39053/250000)⟩, ⟨127, true, (28977/200000)⟩, ⟨147, true, (174323/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨39, true, (184421/500000)⟩, ⟨28, true, (287571/1000000)⟩, ⟨29, true, (28887/100000)⟩, ⟨578, true, (93193/1000000)⟩, ⟨789, true, (60999/500000)⟩, ⟨178, true, (39053/250000)⟩, ⟨127, true, (28977/200000)⟩, ⟨257, true, (95381/1000000)⟩, ⟨279, true, (95339/1000000)⟩, ⟨569, true, (40283/200000)⟩, ⟨469, true, (123977/500000)⟩, ⟨68, true, (98541/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨689, true, (211199/1000000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨139, true, (128377/1000000)⟩, ⟨129, true, (113999/1000000)⟩, ⟨167, true, (26633/250000)⟩, ⟨156, true, (171479/1000000)⟩, ⟨146, true, (43463/200000)⟩, ⟨239, true, (20173/125000)⟩, ⟨269, false, (150663/500000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (159298839/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 30, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 108, 110, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [12, 76, 19], ⟨14, true, (202749/500000)⟩⟩, ⟨.polynomial 39, [13, 74, 11], ⟨49, true, (436137/1000000)⟩⟩, ⟨.polynomial 40, [79, 78, 20], ⟨15, true, (357479/1000000)⟩⟩, ⟨.polynomial 41, [80, 76, 12], ⟨59, true, (77483/200000)⟩⟩, ⟨.polynomial 42, [80, 78, 21], ⟨17, true, (73133/250000)⟩⟩, ⟨.polynomial 43, [81, 16, 19], ⟨18, true, (198641/500000)⟩⟩, ⟨.polynomial 44, [17, 79, 19], ⟨89, true, (20137/50000)⟩⟩, ⟨.polynomial 45, [77, 14, 63], ⟨235, true, (281381/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (281381/1000000)⟩, ⟨89, true, (20137/50000)⟩, ⟨18, true, (198641/500000)⟩, ⟨17, true, (73133/250000)⟩, ⟨59, true, (77483/200000)⟩, ⟨15, true, (357479/1000000)⟩, ⟨49, true, (436137/1000000)⟩, ⟨14, true, (202749/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [15, 70, 11], ⟨258, true, (140787/500000)⟩⟩, ⟨.polynomial 47, [15, 71, 14], ⟨128, true, (394097/1000000)⟩⟩, ⟨.polynomial 48, [72, 18, 14], ⟨289, true, (310337/1000000)⟩⟩, ⟨.polynomial 49, [92, 47], ⟨27, true, (105911/1000000)⟩⟩, ⟨.polynomial 50, [7, 57], ⟨127, true, (9563/50000)⟩⟩, ⟨.polynomial 51, [92, 53], ⟨58, true, (119349/500000)⟩⟩, ⟨.polynomial 52, [85], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 53, [12], ⟨13, true, (357479/1000000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (357479/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨58, true, (119349/500000)⟩, ⟨127, true, (9563/50000)⟩, ⟨27, true, (105911/1000000)⟩, ⟨289, true, (310337/1000000)⟩, ⟨128, true, (394097/1000000)⟩, ⟨258, true, (140787/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 55, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 56, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 57, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [65, 83, 96, 100, 64, 48], ⟨268, false, (267173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,9, false⟩, [66, 84, 97, 101, 23, 37], ⟨269, true, (105793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [67, 85, 98, 102, 6, 7], ⟨136, true, (83569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 86, 99, 103, 23, 43, 38], ⟨369, true, (20019/100000)⟩⟩]
def state7 : List Endpoint := [⟨369, true, (20019/100000)⟩, ⟨136, true, (83569/500000)⟩, ⟨269, true, (105793/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [69, 87, 100, 104, 23, 91], ⟨146, true, (250533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [70, 88, 101, 105, 22, 89], ⟨156, true, (93301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [71, 89, 102, 106, 12, 17, 76], ⟨568, true, (125949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [72, 90, 103, 107, 21, 17], ⟨168, true, (41563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [73, 91, 104, 108, 21, 17, 75], ⟨689, true, (231409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,3, true⟩, [73, 91, 101, 17, 12, 11], ⟨237, false, (204231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [74, 92, 102, 18, 111, 58], ⟨127, false, (9747/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [75, 93, 103, 19, 109, 99, 83], ⟨457, true, (30529/250000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (30529/250000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨689, true, (231409/1000000)⟩, ⟨168, true, (41563/200000)⟩, ⟨568, true, (125949/500000)⟩, ⟨156, true, (93301/500000)⟩, ⟨146, true, (250533/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [76, 94, 104, 20, 18, 23], ⟨578, true, (46771/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 7, 109, 110, 115, 25, 18], ⟨236, true, (72877/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [72, 8, 110, 111, 22, 41, 21], ⟨267, true, (27967/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [73, 9, 111, 112, 36, 26, 25], ⟨268, true, (2393/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 1,9, false⟩, [74, 10, 112, 113, 16, 17], ⟨169, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [75, 11, 113, 114, 109, 4, 42], ⟨678, true, (101983/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [75, 47, 111, 115, 117, 38], ⟨36, true, (12661/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [76, 48, 112, 116, 78, 92, 90], ⟨146, false, (510271/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (510271/1000000)⟩, ⟨36, true, (12661/100000)⟩, ⟨678, true, (101983/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨268, true, (2393/8000)⟩, ⟨267, true, (27967/250000)⟩, ⟨236, true, (72877/500000)⟩, ⟨578, true, (46771/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, false, (510271/1000000)⟩, ⟨36, true, (12661/100000)⟩, ⟨678, true, (101983/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨268, true, (2393/8000)⟩, ⟨267, true, (27967/250000)⟩, ⟨236, true, (72877/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨689, true, (231409/1000000)⟩, ⟨168, true, (41563/200000)⟩, ⟨568, true, (125949/500000)⟩, ⟨156, true, (93301/500000)⟩, ⟨146, true, (250533/1000000)⟩, ⟨369, true, (20019/100000)⟩, ⟨136, true, (83569/500000)⟩, ⟨269, true, (105793/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨127, true, (9563/50000)⟩, ⟨258, true, (140787/500000)⟩, ⟨59, true, (77483/200000)⟩, ⟨49, true, (436137/1000000)⟩, ⟨28, true, (287571/1000000)⟩, ⟨178, true, (39053/250000)⟩, ⟨257, true, (95381/1000000)⟩, ⟨569, true, (40283/200000)⟩, ⟨68, true, (98541/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨269, false, (150663/500000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (14371386680651/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 27, 31, 36, 38, 41, 45, 47, 49, 51, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [45, 27, 77, 80, 46, 54], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [44, 66, 71, 75, 83, 2, 30], ⟨67, true, (98043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [44, 63, 28, 76, 71, 66, 59], ⟨478, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,6, false⟩, [43, 0, 70, 73, 71, 17, 14], ⟨167, true, (8211/62500)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [22, 6, 71, 9, 25, 16], ⟨578, true, (97581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [39, 30, 64, 65, 89, 88, 29], ⟨27, true, (72147/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [40, 31, 65, 66, 12, 74, 10], ⟨267, true, (5309/40000)⟩⟩, ⟨.polynomial 58, [30, 56], ⟨249, true, (322399/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (322399/1000000)⟩, ⟨267, true, (5309/40000)⟩, ⟨27, true, (72147/500000)⟩, ⟨578, true, (97581/1000000)⟩, ⟨167, true, (8211/62500)⟩, ⟨478, true, (28993/250000)⟩, ⟨67, true, (98043/1000000)⟩, ⟨156, false, (92177/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [27, 44], ⟨239, true, (51/250)⟩⟩, ⟨.polynomial 60, [3, 85, 76], ⟨28, true, (165147/500000)⟩⟩, ⟨.polynomial 1, [92, 87, 27], ⟨29, true, (291793/1000000)⟩⟩, ⟨.polynomial 61, [12, 90, 27], ⟨13, true, (96687/250000)⟩⟩, ⟨.polynomial 62, [13, 89, 27], ⟨39, true, (2099/5000)⟩⟩, ⟨.polynomial 63, [42, 92, 27], ⟨14, true, (109679/250000)⟩⟩, ⟨.polynomial 2, [94, 93, 27], ⟨15, true, (186301/500000)⟩⟩, ⟨.polynomial 64, [94, 13, 11], ⟨17, true, (322419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (322419/1000000)⟩, ⟨15, true, (186301/500000)⟩, ⟨14, true, (109679/250000)⟩, ⟨39, true, (2099/5000)⟩, ⟨13, true, (96687/250000)⟩, ⟨29, true, (291793/1000000)⟩, ⟨28, true, (165147/500000)⟩, ⟨239, true, (51/250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [95, 44, 27], ⟨18, true, (99839/250000)⟩⟩, ⟨.polynomial 66, [45, 94, 27], ⟨89, true, (8459/20000)⟩⟩, ⟨.polynomial 67, [88, 85, 15], ⟨248, true, (75493/250000)⟩⟩, ⟨.polynomial 68, [45, 86, 14], ⟨258, true, (142981/500000)⟩⟩, ⟨.polynomial 69, [40, 87, 45], ⟨128, true, (55059/125000)⟩⟩, ⟨.polynomial 70, [14, 88, 23], ⟨268, true, (81927/250000)⟩⟩, ⟨.polynomial 71, [103, 99, 9, 102, 67], ⟨36, true, (133791/1000000)⟩⟩, ⟨.polynomial 9, [106, 4, 13, 94, 60], ⟨24, true, (158123/500000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (158123/500000)⟩, ⟨36, true, (133791/1000000)⟩, ⟨268, true, (81927/250000)⟩, ⟨128, true, (55059/125000)⟩, ⟨258, true, (142981/500000)⟩, ⟨248, true, (75493/250000)⟩, ⟨89, true, (8459/20000)⟩, ⟨18, true, (99839/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [107, 86, 9, 43, 71], ⟨125, true, (381421/1000000)⟩⟩, ⟨.polynomial 12, [13, 93, 104, 44, 76], ⟨136, true, (21853/125000)⟩⟩, ⟨.polynomial 13, [12, 94, 105, 97, 77], ⟨146, true, (32407/125000)⟩⟩, ⟨.polynomial 14, [12, 95, 106, 2, 78], ⟨156, true, (39601/200000)⟩⟩, ⟨.polynomial 15, [107, 48, 12, 96, 79], ⟨167, true, (134891/1000000)⟩⟩, ⟨.polynomial 73, [108, 8, 12, 97, 80], ⟨168, true, (110269/500000)⟩⟩, ⟨.polynomial 16, [101, 83, 98, 86, 30], ⟨129, true, (116927/1000000)⟩⟩, ⟨.polynomial 17, [93, 84, 5, 85, 30], ⟨139, true, (142157/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (142157/1000000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨168, true, (110269/500000)⟩, ⟨167, true, (134891/1000000)⟩, ⟨156, true, (39601/200000)⟩, ⟨146, true, (32407/125000)⟩, ⟨136, true, (21853/125000)⟩, ⟨125, true, (381421/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [87, 85, 86, 2, 31], ⟨189, true, (94159/1000000)⟩⟩, ⟨.polynomial 18, [112, 11, 61, 101, 65], ⟨168, true, (7367/31250)⟩⟩, ⟨.polynomial 22, [89, 116, 13, 114, 14, 113, 73], ⟨68, true, (109453/1000000)⟩⟩, ⟨.polynomial 75, [20, 16, 90, 11, 18, 107, 76], ⟨58, true, (29629/100000)⟩⟩, ⟨.polynomial 24, [13, 5, 113, 55, 23, 104, 87], ⟨369, true, (56919/250000)⟩⟩, ⟨.polynomial 26, [117, 6, 114, 12, 59, 105, 88], ⟨569, true, (1163/5000)⟩⟩, ⟨.polynomial 76, [3, 7, 20, 106, 115, 17, 89], ⟨689, true, (26287/100000)⟩⟩, ⟨.polynomial 27, [102, 33, 62, 113, 26, 109, 87], ⟨279, true, (146429/1000000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (146429/1000000)⟩, ⟨689, true, (26287/100000)⟩, ⟨569, true, (1163/5000)⟩, ⟨369, true, (56919/250000)⟩, ⟨58, true, (29629/100000)⟩, ⟨68, true, (109453/1000000)⟩, ⟨168, true, (7367/31250)⟩, ⟨189, true, (94159/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨279, true, (146429/1000000)⟩, ⟨689, true, (26287/100000)⟩, ⟨569, true, (1163/5000)⟩, ⟨369, true, (56919/250000)⟩, ⟨58, true, (29629/100000)⟩, ⟨68, true, (109453/1000000)⟩, ⟨168, true, (7367/31250)⟩, ⟨189, true, (94159/1000000)⟩, ⟨139, true, (142157/1000000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨167, true, (134891/1000000)⟩, ⟨156, true, (39601/200000)⟩, ⟨146, true, (32407/125000)⟩, ⟨136, true, (21853/125000)⟩, ⟨125, true, (381421/1000000)⟩, ⟨36, true, (133791/1000000)⟩, ⟨248, true, (75493/250000)⟩, ⟨14, true, (109679/250000)⟩, ⟨29, true, (291793/1000000)⟩, ⟨28, true, (165147/500000)⟩, ⟨239, true, (51/250)⟩, ⟨249, true, (322399/1000000)⟩, ⟨27, true, (72147/500000)⟩, ⟨478, true, (28993/250000)⟩, ⟨67, true, (98043/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨169, false, (106957/500000)⟩, ⟨457, true, (30529/250000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨127, true, (9563/50000)⟩, ⟨49, true, (436137/1000000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨269, false, (150663/500000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 21, 26, 29, 30, 31, 32, 34, 37, 38, 39, 43, 47, 48, 49, 58, 59, 60, 63, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [71, 61, 27, 31, 69, 63, 40], ⟨257, true, (56749/500000)⟩⟩, ⟨.polynomial 32, [71, 76, 18, 68, 83, 24, 54], ⟨178, true, (23561/125000)⟩⟩, ⟨.polynomial 33, [23, 77, 35, 69, 20, 25, 55], ⟨789, true, (158449/1000000)⟩⟩, ⟨.polynomial 77, [69, 1, 62, 63, 66, 26, 43], ⟨578, true, (54873/500000)⟩⟩, ⟨.polynomial 78, [19, 82, 17], ⟨13, true, (80323/200000)⟩⟩, ⟨.polynomial 37, [20, 81, 8], ⟨39, true, (454467/1000000)⟩⟩, ⟨.polynomial 38, [40, 84, 18], ⟨14, true, (447439/1000000)⟩⟩, ⟨.polynomial 40, [86, 85, 18], ⟨15, true, (76801/200000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (76801/200000)⟩, ⟨14, true, (447439/1000000)⟩, ⟨39, true, (454467/1000000)⟩, ⟨13, true, (80323/200000)⟩, ⟨578, true, (54873/500000)⟩, ⟨789, true, (158449/1000000)⟩, ⟨178, true, (23561/125000)⟩, ⟨257, true, (56749/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [87, 84, 10], ⟨59, true, (2093/5000)⟩⟩, ⟨.polynomial 42, [87, 33, 19], ⟨17, true, (162967/500000)⟩⟩, ⟨.polynomial 43, [88, 15, 16], ⟨18, true, (438197/1000000)⟩⟩, ⟨.polynomial 44, [16, 87, 12], ⟨89, true, (465323/1000000)⟩⟩, ⟨.polynomial 45, [85, 11, 74], ⟨235, true, (149749/500000)⟩⟩, ⟨.polynomial 79, [42, 41, 74], ⟨123, false, (598581/1000000)⟩⟩, ⟨.polynomial 46, [13, 81, 10], ⟨258, true, (79061/250000)⟩⟩, ⟨.polynomial 80, [83, 50, 41], ⟨129, false, (2639/6250)⟩⟩]
def state16 : List Endpoint := [⟨129, false, (2639/6250)⟩, ⟨258, true, (79061/250000)⟩, ⟨123, false, (598581/1000000)⟩, ⟨235, true, (149749/500000)⟩, ⟨89, true, (465323/1000000)⟩, ⟨18, true, (438197/1000000)⟩, ⟨17, true, (162967/500000)⟩, ⟨59, true, (2093/5000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [48, 83, 14], ⟨128, true, (118187/250000)⟩⟩, ⟨.polynomial 48, [84, 17, 14], ⟨289, true, (198939/500000)⟩⟩, ⟨.polynomial 50, [8, 70], ⟨127, true, (106549/500000)⟩⟩, ⟨.polynomial 52, [5], ⟨234, false, (598581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [72, 88, 98, 101, 15, 51], ⟨136, true, (22341/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [73, 89, 99, 102, 15, 41, 29], ⟨369, true, (240409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [74, 90, 100, 103, 15, 92], ⟨146, true, (261547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [75, 91, 101, 104, 15, 37], ⟨156, true, (201/1000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (201/1000)⟩, ⟨146, true, (261547/1000000)⟩, ⟨369, true, (240409/1000000)⟩, ⟨136, true, (22341/125000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨127, true, (106549/500000)⟩, ⟨289, true, (198939/500000)⟩, ⟨128, true, (118187/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (201/1000)⟩, ⟨146, true, (261547/1000000)⟩, ⟨369, true, (240409/1000000)⟩, ⟨136, true, (22341/125000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨127, true, (106549/500000)⟩, ⟨289, true, (198939/500000)⟩, ⟨128, true, (118187/250000)⟩, ⟨129, false, (2639/6250)⟩, ⟨258, true, (79061/250000)⟩, ⟨235, true, (149749/500000)⟩, ⟨89, true, (465323/1000000)⟩, ⟨18, true, (438197/1000000)⟩, ⟨17, true, (162967/500000)⟩, ⟨59, true, (2093/5000)⟩, ⟨39, true, (454467/1000000)⟩, ⟨178, true, (23561/125000)⟩, ⟨257, true, (56749/500000)⟩, ⟨569, true, (1163/5000)⟩, ⟨58, true, (29629/100000)⟩, ⟨68, true, (109453/1000000)⟩, ⟨189, true, (94159/1000000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨248, true, (75493/250000)⟩, ⟨28, true, (165147/500000)⟩, ⟨27, true, (72147/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 22, 23, 26, 28, 29, 31, 33, 40, 43, 46, 49, 54, 55, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [45, 59, 69, 72, 19, 9, 49], ⟨568, true, (55539/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [46, 60, 70, 73, 14, 6], ⟨167, true, (141549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [47, 61, 71, 74, 14, 9], ⟨168, true, (239213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [48, 62, 72, 75, 14, 9, 24], ⟨689, true, (135691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [48, 62, 70, 29, 23, 13], ⟨578, true, (110131/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [46, 5, 74, 75, 79, 15, 33], ⟨236, true, (148307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [47, 6, 75, 76, 31, 23, 11], ⟨267, true, (136911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [48, 7, 76, 77, 31, 16, 14], ⟨268, true, (21411/62500)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (21411/62500)⟩, ⟨267, true, (136911/1000000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨578, true, (110131/1000000)⟩, ⟨689, true, (135691/500000)⟩, ⟨168, true, (239213/1000000)⟩, ⟨167, true, (141549/1000000)⟩, ⟨568, true, (55539/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [49, 8, 77, 78, 74, 3, 24], ⟨678, true, (108869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [49, 27, 76, 79, 80, 24], ⟨36, true, (34669/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [14, 67, 70, 74, 82, 0, 39], ⟨67, true, (20087/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [49, 65, 28, 75, 34, 67, 62], ⟨478, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [39, 3, 70, 5, 21, 11], ⟨578, true, (112763/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [46, 29, 65, 66, 87, 86, 37], ⟨27, true, (37513/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [47, 30, 66, 67, 8, 73, 6], ⟨267, true, (70873/500000)⟩⟩, ⟨.polynomial 59, [43, 23], ⟨239, true, (107979/500000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (107979/500000)⟩, ⟨267, true, (70873/500000)⟩, ⟨27, true, (37513/250000)⟩, ⟨578, true, (112763/1000000)⟩, ⟨478, true, (118809/1000000)⟩, ⟨67, true, (20087/200000)⟩, ⟨36, true, (34669/250000)⟩, ⟨678, true, (108869/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [2, 82, 74], ⟨28, true, (84013/250000)⟩⟩, ⟨.polynomial 61, [7, 86, 20], ⟨13, true, (102601/250000)⟩⟩, ⟨.polynomial 62, [8, 85, 20], ⟨39, true, (94417/200000)⟩⟩, ⟨.polynomial 63, [48, 88, 20], ⟨14, true, (44973/100000)⟩⟩, ⟨.polynomial 2, [90, 89, 20], ⟨15, true, (387/1000)⟩⟩, ⟨.polynomial 64, [90, 10, 19], ⟨17, true, (41873/125000)⟩⟩, ⟨.polynomial 65, [91, 42, 19], ⟨18, true, (220833/500000)⟩⟩, ⟨.polynomial 66, [43, 90, 19], ⟨89, true, (94767/200000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (94767/200000)⟩, ⟨18, true, (220833/500000)⟩, ⟨17, true, (41873/125000)⟩, ⟨15, true, (387/1000)⟩, ⟨14, true, (44973/100000)⟩, ⟨39, true, (94417/200000)⟩, ⟨13, true, (102601/250000)⟩, ⟨28, true, (84013/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 67, [84, 82, 12], ⟨248, true, (304809/1000000)⟩⟩, ⟨.polynomial 68, [42, 83, 12], ⟨258, true, (319261/1000000)⟩⟩, ⟨.polynomial 69, [31, 84, 42], ⟨128, true, (247293/500000)⟩⟩, ⟨.polynomial 70, [12, 85, 18], ⟨268, true, (68723/200000)⟩⟩, ⟨.polynomial 71, [99, 95, 9, 98, 68], ⟨36, true, (70579/500000)⟩⟩, ⟨.polynomial 9, [102, 4, 12, 90, 63], ⟨24, true, (40119/125000)⟩⟩, ⟨.polynomial 72, [103, 85, 9, 58, 72], ⟨125, true, (387507/1000000)⟩⟩, ⟨.polynomial 12, [13, 90, 100, 59, 76], ⟨136, true, (45259/250000)⟩⟩]
def state21 : List Endpoint := [⟨136, true, (45259/250000)⟩, ⟨125, true, (387507/1000000)⟩, ⟨24, true, (40119/125000)⟩, ⟨36, true, (70579/500000)⟩, ⟨268, true, (68723/200000)⟩, ⟨128, true, (247293/500000)⟩, ⟨258, true, (319261/1000000)⟩, ⟨248, true, (304809/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [12, 91, 101, 93, 77], ⟨146, true, (65537/250000)⟩⟩, ⟨.polynomial 14, [12, 92, 102, 2, 78], ⟨156, true, (25423/125000)⟩⟩, ⟨.polynomial 15, [103, 39, 12, 93, 79], ⟨167, true, (5757/40000)⟩⟩, ⟨.polynomial 17, [90, 82, 3, 83, 61], ⟨139, true, (14341/100000)⟩⟩, ⟨.polynomial 18, [105, 8, 56, 95, 67], ⟨168, true, (250577/1000000)⟩⟩, ⟨.polynomial 81, [11, 28, 95, 36, 64], ⟨578, true, (56689/500000)⟩⟩, ⟨.polynomial 22, [87, 110, 11, 108, 12, 107, 74], ⟨68, true, (119291/1000000)⟩⟩, ⟨.polynomial 75, [18, 14, 88, 9, 16, 101, 76], ⟨58, true, (19513/62500)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (19513/62500)⟩, ⟨68, true, (119291/1000000)⟩, ⟨578, true, (56689/500000)⟩, ⟨168, true, (250577/1000000)⟩, ⟨139, true, (14341/100000)⟩, ⟨167, true, (5757/40000)⟩, ⟨156, true, (25423/125000)⟩, ⟨146, true, (65537/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨58, true, (19513/62500)⟩, ⟨68, true, (119291/1000000)⟩, ⟨578, true, (56689/500000)⟩, ⟨168, true, (250577/1000000)⟩, ⟨139, true, (14341/100000)⟩, ⟨167, true, (5757/40000)⟩, ⟨156, true, (25423/125000)⟩, ⟨146, true, (65537/250000)⟩, ⟨136, true, (45259/250000)⟩, ⟨125, true, (387507/1000000)⟩, ⟨36, true, (70579/500000)⟩, ⟨128, true, (247293/500000)⟩, ⟨248, true, (304809/1000000)⟩, ⟨89, true, (94767/200000)⟩, ⟨14, true, (44973/100000)⟩, ⟨39, true, (94417/200000)⟩, ⟨28, true, (84013/250000)⟩, ⟨239, true, (107979/500000)⟩, ⟨267, true, (70873/500000)⟩, ⟨27, true, (37513/250000)⟩, ⟨478, true, (118809/1000000)⟩, ⟨67, true, (20087/200000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨568, true, (55539/200000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨127, true, (106549/500000)⟩, ⟨59, true, (2093/5000)⟩, ⟨257, true, (56749/500000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 20, 21, 23, 24, 25, 26, 28, 29, 34, 39, 44, 45, 54, 57, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [10, 28, 70, 31, 15, 62, 48], ⟨369, true, (121919/500000)⟩⟩, ⟨.polynomial 26, [74, 29, 71, 10, 27, 63, 49], ⟨569, true, (242387/1000000)⟩⟩, ⟨.polynomial 76, [3, 30, 15, 64, 72, 13, 50], ⟨689, true, (293691/1000000)⟩⟩, ⟨.polynomial 82, [79, 26, 14, 76, 19, 9, 45], ⟨256, true, (127373/500000)⟩⟩, ⟨.polynomial 32, [68, 73, 18, 65, 80, 24, 53], ⟨178, true, (47811/250000)⟩⟩, ⟨.polynomial 78, [15, 77, 13], ⟨13, true, (207597/500000)⟩⟩, ⟨.polynomial 37, [16, 76, 5], ⟨39, true, (119499/250000)⟩⟩, ⟨.polynomial 38, [39, 79, 14], ⟨14, true, (450331/1000000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (450331/1000000)⟩, ⟨39, true, (119499/250000)⟩, ⟨13, true, (207597/500000)⟩, ⟨178, true, (47811/250000)⟩, ⟨256, true, (127373/500000)⟩, ⟨689, true, (293691/1000000)⟩, ⟨569, true, (242387/1000000)⟩, ⟨369, true, (121919/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [81, 80, 14], ⟨15, true, (48673/125000)⟩⟩, ⟨.polynomial 41, [82, 79, 7], ⟨59, true, (428387/1000000)⟩⟩, ⟨.polynomial 42, [82, 31, 15], ⟨17, true, (4217/12500)⟩⟩, ⟨.polynomial 43, [83, 12, 14], ⟨18, true, (115717/250000)⟩⟩, ⟨.polynomial 44, [13, 82, 9], ⟨89, true, (252991/500000)⟩⟩, ⟨.polynomial 46, [40, 74, 15], ⟨258, true, (79969/250000)⟩⟩, ⟨.polynomial 47, [39, 75, 9], ⟨128, true, (248671/500000)⟩⟩, ⟨.polynomial 50, [4, 63], ⟨127, true, (220569/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (220569/1000000)⟩, ⟨128, true, (248671/500000)⟩, ⟨258, true, (79969/250000)⟩, ⟨89, true, (252991/500000)⟩, ⟨18, true, (115717/250000)⟩, ⟨17, true, (4217/12500)⟩, ⟨59, true, (428387/1000000)⟩, ⟨15, true, (48673/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [64, 78, 88, 91, 10, 47], ⟨136, true, (91147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [65, 79, 89, 92, 10, 34, 21], ⟨369, true, (125161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [66, 80, 90, 93, 10, 82], ⟨146, true, (131153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [67, 81, 91, 94, 10, 28], ⟨156, true, (20401/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [68, 82, 92, 95, 20, 6, 72], ⟨568, true, (282829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [69, 83, 93, 96, 10, 5], ⟨167, true, (146511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [70, 84, 94, 97, 10, 7], ⟨168, true, (5043/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [70, 84, 92, 42, 23, 9], ⟨578, true, (56823/500000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (56823/500000)⟩, ⟨168, true, (5043/20000)⟩, ⟨167, true, (146511/1000000)⟩, ⟨568, true, (282829/1000000)⟩, ⟨156, true, (20401/100000)⟩, ⟨146, true, (131153/500000)⟩, ⟨369, true, (125161/500000)⟩, ⟨136, true, (91147/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [68, 4, 96, 97, 40, 10, 9], ⟨268, true, (349883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [69, 5, 97, 98, 94, 1, 20], ⟨678, true, (13719/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 24, 96, 99, 100, 19], ⟨36, true, (141991/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 87, 90, 94, 102, 0, 59], ⟨67, true, (2019/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [69, 85, 55, 95, 40, 87, 82], ⟨478, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [59, 3, 90, 47, 15, 8], ⟨578, true, (4597/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [66, 25, 85, 86, 107, 106, 46], ⟨27, true, (37707/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [67, 26, 86, 87, 53, 93, 6], ⟨267, true, (17869/125000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (17869/125000)⟩, ⟨27, true, (37707/250000)⟩, ⟨578, true, (4597/40000)⟩, ⟨478, true, (2979/25000)⟩, ⟨67, true, (2019/20000)⟩, ⟨36, true, (141991/1000000)⟩, ⟨678, true, (13719/125000)⟩, ⟨268, true, (349883/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨267, true, (17869/125000)⟩, ⟨27, true, (37707/250000)⟩, ⟨578, true, (4597/40000)⟩, ⟨478, true, (2979/25000)⟩, ⟨67, true, (2019/20000)⟩, ⟨36, true, (141991/1000000)⟩, ⟨678, true, (13719/125000)⟩, ⟨268, true, (349883/1000000)⟩, ⟨168, true, (5043/20000)⟩, ⟨167, true, (146511/1000000)⟩, ⟨568, true, (282829/1000000)⟩, ⟨156, true, (20401/100000)⟩, ⟨146, true, (131153/500000)⟩, ⟨369, true, (125161/500000)⟩, ⟨136, true, (91147/500000)⟩, ⟨127, true, (220569/1000000)⟩, ⟨89, true, (252991/500000)⟩, ⟨59, true, (428387/1000000)⟩, ⟨178, true, (47811/250000)⟩, ⟨256, true, (127373/500000)⟩, ⟨68, true, (119291/1000000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 27, 28, 33, 49, 54, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [1, 65, 57], ⟨28, true, (84207/250000)⟩⟩, ⟨.polynomial 61, [6, 69, 15], ⟨13, true, (83457/200000)⟩⟩, ⟨.polynomial 62, [7, 68, 15], ⟨39, true, (485313/1000000)⟩⟩, ⟨.polynomial 63, [32, 71, 15], ⟨14, true, (450489/1000000)⟩⟩, ⟨.polynomial 2, [73, 72, 15], ⟨15, true, (39001/100000)⟩⟩, ⟨.polynomial 64, [73, 9, 14], ⟨17, true, (340461/1000000)⟩⟩, ⟨.polynomial 65, [74, 26, 14], ⟨18, true, (464441/1000000)⟩⟩, ⟨.polynomial 67, [66, 64, 10], ⟨248, true, (7629/25000)⟩⟩]
def state27 : List Endpoint := [⟨248, true, (7629/25000)⟩, ⟨18, true, (464441/1000000)⟩, ⟨17, true, (340461/1000000)⟩, ⟨15, true, (39001/100000)⟩, ⟨14, true, (450489/1000000)⟩, ⟨39, true, (485313/1000000)⟩, ⟨13, true, (83457/200000)⟩, ⟨28, true, (84207/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 68, [32, 65, 10], ⟨258, true, (321423/1000000)⟩⟩, ⟨.polynomial 69, [24, 66, 27], ⟨128, true, (504813/1000000)⟩⟩, ⟨.polynomial 71, [80, 76, 7, 79, 50], ⟨36, true, (71511/500000)⟩⟩, ⟨.polynomial 9, [83, 3, 10, 71, 45], ⟨24, true, (40197/125000)⟩⟩, ⟨.polynomial 72, [84, 66, 7, 40, 54], ⟨125, true, (19439/50000)⟩⟩, ⟨.polynomial 12, [11, 71, 81, 41, 57], ⟨136, true, (182843/1000000)⟩⟩, ⟨.polynomial 13, [10, 72, 82, 74, 58], ⟨146, true, (65587/250000)⟩⟩, ⟨.polynomial 15, [83, 30, 9, 73, 59], ⟨167, true, (5893/40000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (5893/40000)⟩, ⟨146, true, (65587/250000)⟩, ⟨136, true, (182843/1000000)⟩, ⟨125, true, (19439/50000)⟩, ⟨24, true, (40197/125000)⟩, ⟨36, true, (71511/500000)⟩, ⟨128, true, (504813/1000000)⟩, ⟨258, true, (321423/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [70, 62, 2, 63, 42], ⟨139, true, (5751/40000)⟩⟩, ⟨.polynomial 81, [8, 23, 74, 27, 44], ⟨578, true, (115243/1000000)⟩⟩, ⟨.polynomial 22, [66, 89, 8, 87, 9, 86, 54], ⟨68, true, (24137/200000)⟩⟩, ⟨.polynomial 83, [6, 85, 77, 36, 38, 86, 62], ⟨156, true, (204561/1000000)⟩⟩, ⟨.polynomial 84, [78, 36, 27, 87, 10, 86, 63], ⟨168, true, (64917/250000)⟩⟩, ⟨.polynomial 75, [16, 13, 69, 9, 14, 82, 58], ⟨58, true, (318099/1000000)⟩⟩, ⟨.polynomial 26, [91, 47, 88, 9, 39, 80, 66], ⟨569, true, (61323/250000)⟩⟩, ⟨.polynomial 76, [4, 48, 39, 81, 89, 13, 67], ⟨689, true, (305279/1000000)⟩⟩]
def state29 : List Endpoint := [⟨689, true, (305279/1000000)⟩, ⟨569, true, (61323/250000)⟩, ⟨58, true, (318099/1000000)⟩, ⟨168, true, (64917/250000)⟩, ⟨156, true, (204561/1000000)⟩, ⟨68, true, (24137/200000)⟩, ⟨578, true, (115243/1000000)⟩, ⟨139, true, (5751/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [96, 34, 14, 93, 23, 4, 63], ⟨256, true, (258647/1000000)⟩⟩, ⟨.polynomial 32, [85, 90, 21, 82, 97, 28, 70], ⟨178, true, (383/2000)⟩⟩, ⟨.polynomial 78, [15, 94, 12], ⟨13, true, (83773/200000)⟩⟩, ⟨.polynomial 37, [16, 93, 40], ⟨39, true, (60793/125000)⟩⟩, ⟨.polynomial 38, [57, 96, 13], ⟨14, true, (450531/1000000)⟩⟩, ⟨.polynomial 40, [98, 97, 9], ⟨15, true, (390561/1000000)⟩⟩, ⟨.polynomial 41, [99, 96, 7], ⟨59, true, (107823/250000)⟩⟩, ⟨.polynomial 42, [99, 35, 15], ⟨17, true, (13651/40000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (13651/40000)⟩, ⟨59, true, (107823/250000)⟩, ⟨15, true, (390561/1000000)⟩, ⟨14, true, (450531/1000000)⟩, ⟨39, true, (60793/125000)⟩, ⟨13, true, (83773/200000)⟩, ⟨178, true, (383/2000)⟩, ⟨256, true, (258647/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨17, true, (13651/40000)⟩, ⟨59, true, (107823/250000)⟩, ⟨15, true, (390561/1000000)⟩, ⟨14, true, (450531/1000000)⟩, ⟨39, true, (60793/125000)⟩, ⟨13, true, (83773/200000)⟩, ⟨178, true, (383/2000)⟩, ⟨256, true, (258647/1000000)⟩, ⟨689, true, (305279/1000000)⟩, ⟨569, true, (61323/250000)⟩, ⟨58, true, (318099/1000000)⟩, ⟨168, true, (64917/250000)⟩, ⟨68, true, (24137/200000)⟩, ⟨578, true, (115243/1000000)⟩, ⟨139, true, (5751/40000)⟩, ⟨125, true, (19439/50000)⟩, ⟨248, true, (7629/25000)⟩, ⟨28, true, (84207/250000)⟩, ⟨267, true, (17869/125000)⟩, ⟨127, true, (220569/1000000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 24, 31, 32, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [67, 12, 11], ⟨18, true, (473353/1000000)⟩⟩, ⟨.polynomial 44, [13, 66, 9], ⟨89, true, (129741/250000)⟩⟩, ⟨.polynomial 46, [25, 58, 15], ⟨258, true, (321741/1000000)⟩⟩, ⟨.polynomial 47, [22, 59, 9], ⟨128, true, (505069/1000000)⟩⟩, ⟨.polynomial 50, [4, 47], ⟨127, true, (223129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [48, 62, 72, 75, 10, 32], ⟨136, true, (91629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 63, 73, 76, 10, 26, 20], ⟨369, true, (15793/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [50, 64, 74, 77, 10, 66], ⟨146, true, (262359/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (262359/1000000)⟩, ⟨369, true, (15793/62500)⟩, ⟨136, true, (91629/500000)⟩, ⟨127, true, (223129/1000000)⟩, ⟨128, true, (505069/1000000)⟩, ⟨258, true, (321741/1000000)⟩, ⟨89, true, (129741/250000)⟩, ⟨18, true, (473353/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [51, 65, 75, 78, 10, 23], ⟨156, true, (102327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [52, 66, 76, 79, 19, 6, 56], ⟨568, true, (142433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [53, 67, 77, 80, 10, 5], ⟨167, true, (148211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [51, 2, 78, 79, 28, 8, 7], ⟨268, true, (88063/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [52, 3, 79, 80, 76, 25, 18], ⟨678, true, (55007/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [52, 22, 78, 81, 82, 17], ⟨36, true, (2237/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [36, 69, 72, 76, 84, 0, 42], ⟨67, true, (101133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [52, 67, 38, 77, 31, 69, 64], ⟨478, true, (119203/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (119203/1000000)⟩, ⟨67, true, (101133/1000000)⟩, ⟨36, true, (2237/15625)⟩, ⟨678, true, (55007/500000)⟩, ⟨268, true, (88063/250000)⟩, ⟨167, true, (148211/1000000)⟩, ⟨568, true, (142433/500000)⟩, ⟨156, true, (102327/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [42, 3, 72, 34, 13, 6], ⟨578, true, (115821/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [49, 23, 67, 68, 89, 88, 34], ⟨27, true, (150933/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [50, 24, 68, 69, 39, 75, 6], ⟨267, true, (35823/250000)⟩⟩, ⟨.polynomial 60, [1, 83, 75], ⟨28, true, (336933/1000000)⟩⟩, ⟨.polynomial 61, [6, 87, 14], ⟨13, true, (209713/500000)⟩⟩, ⟨.polynomial 62, [7, 86, 14], ⟨39, true, (61107/125000)⟩⟩, ⟨.polynomial 63, [50, 89, 14], ⟨14, true, (225271/500000)⟩⟩, ⟨.polynomial 2, [91, 90, 14], ⟨15, true, (195327/500000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (195327/500000)⟩, ⟨14, true, (225271/500000)⟩, ⟨39, true, (61107/125000)⟩, ⟨13, true, (209713/500000)⟩, ⟨28, true, (336933/1000000)⟩, ⟨267, true, (35823/250000)⟩, ⟨27, true, (150933/1000000)⟩, ⟨578, true, (115821/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [91, 9, 13], ⟨17, true, (42793/125000)⟩⟩, ⟨.polynomial 67, [83, 81, 9], ⟨248, true, (305203/1000000)⟩⟩, ⟨.polynomial 68, [49, 82, 9], ⟨258, true, (322319/1000000)⟩⟩, ⟨.polynomial 69, [22, 83, 33], ⟨128, true, (507629/1000000)⟩⟩, ⟨.polynomial 71, [97, 93, 6, 96, 67], ⟨36, true, (143521/1000000)⟩⟩, ⟨.polynomial 9, [100, 3, 9, 88, 62], ⟨24, true, (321659/1000000)⟩⟩, ⟨.polynomial 72, [101, 83, 6, 57, 71], ⟨125, true, (97263/250000)⟩⟩, ⟨.polynomial 12, [10, 88, 98, 58, 74], ⟨136, true, (36681/200000)⟩⟩]
def state34 : List Endpoint := [⟨136, true, (36681/200000)⟩, ⟨125, true, (97263/250000)⟩, ⟨24, true, (321659/1000000)⟩, ⟨36, true, (143521/1000000)⟩, ⟨128, true, (507629/1000000)⟩, ⟨258, true, (322319/1000000)⟩, ⟨248, true, (305203/1000000)⟩, ⟨17, true, (42793/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [9, 89, 99, 91, 75], ⟨146, true, (131181/500000)⟩⟩, ⟨.polynomial 15, [100, 28, 8, 90, 76], ⟨167, true, (37123/250000)⟩⟩, ⟨.polynomial 17, [87, 79, 2, 80, 59], ⟨139, true, (8993/62500)⟩⟩, ⟨.polynomial 81, [8, 22, 91, 25, 61], ⟨578, true, (5797/50000)⟩⟩, ⟨.polynomial 22, [83, 106, 8, 104, 9, 103, 71], ⟨68, true, (121103/1000000)⟩⟩, ⟨.polynomial 83, [6, 102, 94, 38, 44, 103, 79], ⟨156, true, (205911/1000000)⟩⟩, ⟨.polynomial 84, [95, 36, 26, 104, 10, 103, 80], ⟨168, true, (52627/200000)⟩⟩, ⟨.polynomial 75, [15, 13, 86, 9, 38, 99, 75], ⟨58, true, (320131/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (320131/1000000)⟩, ⟨168, true, (52627/200000)⟩, ⟨156, true, (205911/1000000)⟩, ⟨68, true, (121103/1000000)⟩, ⟨578, true, (5797/50000)⟩, ⟨139, true, (8993/62500)⟩, ⟨167, true, (37123/250000)⟩, ⟨146, true, (131181/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨58, true, (320131/1000000)⟩, ⟨168, true, (52627/200000)⟩, ⟨156, true, (205911/1000000)⟩, ⟨68, true, (121103/1000000)⟩, ⟨578, true, (5797/50000)⟩, ⟨139, true, (8993/62500)⟩, ⟨167, true, (37123/250000)⟩, ⟨146, true, (131181/500000)⟩, ⟨136, true, (36681/200000)⟩, ⟨125, true, (97263/250000)⟩, ⟨36, true, (143521/1000000)⟩, ⟨128, true, (507629/1000000)⟩, ⟨248, true, (305203/1000000)⟩, ⟨14, true, (225271/500000)⟩, ⟨28, true, (336933/1000000)⟩, ⟨267, true, (35823/250000)⟩, ⟨478, true, (119203/1000000)⟩, ⟨67, true, (101133/1000000)⟩, ⟨568, true, (142433/500000)⟩, ⟨369, true, (15793/62500)⟩, ⟨127, true, (223129/1000000)⟩, ⟨89, true, (129741/250000)⟩, ⟨59, true, (107823/250000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 20, 21, 24, 25, 30, 33, 35, 38, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [71, 27, 68, 9, 22, 60, 46], ⟨569, true, (123063/500000)⟩⟩, ⟨.polynomial 76, [4, 28, 22, 61, 69, 12, 47], ⟨689, true, (61913/200000)⟩⟩, ⟨.polynomial 82, [76, 20, 13, 73, 16, 4, 43], ⟨256, true, (260383/1000000)⟩⟩, ⟨.polynomial 32, [65, 70, 16, 62, 77, 19, 50], ⟨178, true, (95763/500000)⟩⟩, ⟨.polynomial 78, [14, 74, 12], ⟨13, true, (209963/500000)⟩⟩, ⟨.polynomial 37, [15, 73, 24], ⟨39, true, (489209/1000000)⟩⟩, ⟨.polynomial 38, [37, 76, 13], ⟨14, true, (90109/200000)⟩⟩, ⟨.polynomial 40, [78, 77, 9], ⟨15, true, (391911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (391911/1000000)⟩, ⟨14, true, (90109/200000)⟩, ⟨39, true, (489209/1000000)⟩, ⟨13, true, (209963/500000)⟩, ⟨178, true, (95763/500000)⟩, ⟨256, true, (260383/1000000)⟩, ⟨689, true, (61913/200000)⟩, ⟨569, true, (123063/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [79, 76, 7], ⟨59, true, (216063/500000)⟩⟩, ⟨.polynomial 42, [79, 26, 15], ⟨17, true, (2741/8000)⟩⟩, ⟨.polynomial 43, [80, 13, 11], ⟨18, true, (238619/500000)⟩⟩, ⟨.polynomial 44, [14, 79, 9], ⟨89, true, (130917/250000)⟩⟩, ⟨.polynomial 46, [38, 71, 16], ⟨258, true, (161219/500000)⟩⟩, ⟨.polynomial 47, [33, 72, 9], ⟨128, true, (101531/200000)⟩⟩, ⟨.polynomial 50, [4, 60], ⟨127, true, (224011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [61, 75, 85, 88, 10, 45], ⟨136, true, (183537/1000000)⟩⟩]
def state37 : List Endpoint := [⟨136, true, (183537/1000000)⟩, ⟨127, true, (224011/1000000)⟩, ⟨128, true, (101531/200000)⟩, ⟨258, true, (161219/500000)⟩, ⟨89, true, (130917/250000)⟩, ⟨18, true, (238619/500000)⟩, ⟨17, true, (2741/8000)⟩, ⟨59, true, (216063/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [62, 76, 86, 89, 10, 39, 21], ⟨369, true, (126747/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [63, 77, 87, 90, 17, 4, 67], ⟨568, true, (142791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [64, 78, 88, 91, 8, 3], ⟨167, true, (74399/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [62, 21, 89, 90, 33, 6, 5], ⟨268, true, (353059/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [63, 22, 90, 91, 87, 24, 16], ⟨678, true, (22023/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [63, 20, 89, 92, 93, 15], ⟨36, true, (143571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [47, 80, 83, 87, 95, 0, 53], ⟨67, true, (25299/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [63, 78, 49, 88, 35, 80, 75], ⟨478, true, (14901/125000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (14901/125000)⟩, ⟨67, true, (25299/250000)⟩, ⟨36, true, (143571/1000000)⟩, ⟨678, true, (22023/200000)⟩, ⟨268, true, (353059/1000000)⟩, ⟨167, true, (74399/500000)⟩, ⟨568, true, (142791/500000)⟩, ⟨369, true, (126747/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [53, 3, 83, 39, 11, 6], ⟨578, true, (2323/20000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [60, 21, 78, 79, 100, 99, 39], ⟨27, true, (150947/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [61, 22, 79, 80, 50, 86, 6], ⟨267, true, (143403/1000000)⟩⟩, ⟨.polynomial 60, [1, 94, 86], ⟨28, true, (336947/1000000)⟩⟩, ⟨.polynomial 61, [6, 98, 12], ⟨13, true, (105027/250000)⟩⟩, ⟨.polynomial 62, [7, 97, 12], ⟨39, true, (98013/200000)⟩⟩, ⟨.polynomial 64, [100, 7, 11], ⟨17, true, (171497/500000)⟩⟩, ⟨.polynomial 67, [92, 90, 7], ⟨248, true, (38151/125000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (38151/125000)⟩, ⟨17, true, (171497/500000)⟩, ⟨39, true, (98013/200000)⟩, ⟨13, true, (105027/250000)⟩, ⟨28, true, (336947/1000000)⟩, ⟨267, true, (143403/1000000)⟩, ⟨27, true, (150947/1000000)⟩, ⟨578, true, (2323/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨248, true, (38151/125000)⟩, ⟨17, true, (171497/500000)⟩, ⟨39, true, (98013/200000)⟩, ⟨13, true, (105027/250000)⟩, ⟨28, true, (336947/1000000)⟩, ⟨267, true, (143403/1000000)⟩, ⟨578, true, (2323/20000)⟩, ⟨478, true, (14901/125000)⟩, ⟨67, true, (25299/250000)⟩, ⟨678, true, (22023/200000)⟩, ⟨268, true, (353059/1000000)⟩, ⟨568, true, (142791/500000)⟩, ⟨369, true, (126747/500000)⟩, ⟨127, true, (224011/1000000)⟩, ⟨89, true, (130917/250000)⟩, ⟨18, true, (238619/500000)⟩, ⟨59, true, (216063/500000)⟩, ⟨15, true, (391911/1000000)⟩, ⟨14, true, (90109/200000)⟩, ⟨178, true, (95763/500000)⟩, ⟨256, true, (260383/1000000)⟩, ⟨168, true, (52627/200000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 17, 20, 21, 23, 24, 25, 28, 29, 33, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [25, 58, 6], ⟨258, true, (40331/125000)⟩⟩, ⟨.polynomial 69, [14, 59, 20], ⟨128, true, (508537/1000000)⟩⟩, ⟨.polynomial 71, [73, 69, 4, 72, 43], ⟨36, true, (35923/250000)⟩⟩, ⟨.polynomial 9, [76, 3, 7, 64, 38], ⟨24, true, (32167/100000)⟩⟩, ⟨.polynomial 72, [77, 59, 21, 33, 47], ⟨125, true, (24349/62500)⟩⟩, ⟨.polynomial 12, [8, 64, 74, 34, 50], ⟨136, true, (36717/200000)⟩⟩, ⟨.polynomial 15, [75, 19, 7, 65, 51], ⟨167, true, (74447/500000)⟩⟩, ⟨.polynomial 17, [62, 54, 1, 55, 34], ⟨139, true, (35981/250000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (35981/250000)⟩, ⟨167, true, (74447/500000)⟩, ⟨136, true, (36717/200000)⟩, ⟨125, true, (24349/62500)⟩, ⟨24, true, (32167/100000)⟩, ⟨36, true, (35923/250000)⟩, ⟨128, true, (508537/1000000)⟩, ⟨258, true, (40331/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [57, 55, 56, 29, 35], ⟨189, true, (51377/500000)⟩⟩, ⟨.polynomial 81, [8, 18, 67, 20, 37], ⟨578, true, (116193/1000000)⟩⟩, ⟨.polynomial 22, [59, 82, 8, 80, 9, 79, 47], ⟨68, true, (60621/500000)⟩⟩, ⟨.polynomial 83, [6, 78, 70, 27, 31, 79, 55], ⟨156, true, (206503/1000000)⟩⟩, ⟨.polynomial 84, [71, 26, 22, 80, 10, 79, 56], ⟨168, true, (6609/25000)⟩⟩, ⟨.polynomial 75, [30, 13, 62, 9, 28, 75, 51], ⟨58, true, (5021/15625)⟩⟩, ⟨.polynomial 26, [84, 40, 81, 9, 30, 73, 59], ⟨569, true, (49297/200000)⟩⟩, ⟨.polynomial 76, [4, 41, 29, 74, 82, 13, 60], ⟨689, true, (62217/200000)⟩⟩]
def state41 : List Endpoint := [⟨689, true, (62217/200000)⟩, ⟨569, true, (49297/200000)⟩, ⟨58, true, (5021/15625)⟩, ⟨168, true, (6609/25000)⟩, ⟨156, true, (206503/1000000)⟩, ⟨68, true, (60621/500000)⟩, ⟨578, true, (116193/1000000)⟩, ⟨189, true, (51377/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [89, 27, 14, 86, 20, 4, 56], ⟨256, true, (261029/1000000)⟩⟩, ⟨.polynomial 32, [78, 83, 35, 75, 90, 24, 63], ⟨178, true, (23941/125000)⟩⟩, ⟨.polynomial 78, [15, 87, 12], ⟨13, true, (420277/1000000)⟩⟩, ⟨.polynomial 37, [16, 86, 31], ⟨39, true, (245093/500000)⟩⟩, ⟨.polynomial 40, [90, 89, 8], ⟨15, true, (392503/1000000)⟩⟩, ⟨.polynomial 41, [91, 88, 6], ⟨59, true, (86497/200000)⟩⟩, ⟨.polynomial 42, [91, 30, 15], ⟨17, true, (34309/100000)⟩⟩, ⟨.polynomial 43, [92, 12, 10], ⟨18, true, (239301/500000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (239301/500000)⟩, ⟨17, true, (34309/100000)⟩, ⟨59, true, (86497/200000)⟩, ⟨15, true, (392503/1000000)⟩, ⟨39, true, (245093/500000)⟩, ⟨13, true, (420277/1000000)⟩, ⟨178, true, (23941/125000)⟩, ⟨256, true, (261029/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [13, 91, 8], ⟨89, true, (525327/1000000)⟩⟩, ⟨.polynomial 46, [50, 83, 15], ⟨258, true, (322691/1000000)⟩⟩, ⟨.polynomial 47, [39, 84, 8], ⟨128, true, (508539/1000000)⟩⟩, ⟨.polynomial 50, [4, 72], ⟨127, true, (44863/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [73, 87, 97, 100, 9, 57], ⟨136, true, (183629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [74, 88, 98, 101, 9, 51, 21], ⟨369, true, (31721/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [75, 89, 99, 102, 16, 4, 79], ⟨568, true, (285967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [76, 90, 100, 103, 8, 3], ⟨167, true, (148999/1000000)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (148999/1000000)⟩, ⟨568, true, (285967/1000000)⟩, ⟨369, true, (31721/125000)⟩, ⟨136, true, (183629/1000000)⟩, ⟨127, true, (44863/200000)⟩, ⟨128, true, (508539/1000000)⟩, ⟨258, true, (322691/1000000)⟩, ⟨89, true, (525327/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨167, true, (148999/1000000)⟩, ⟨568, true, (285967/1000000)⟩, ⟨369, true, (31721/125000)⟩, ⟨136, true, (183629/1000000)⟩, ⟨127, true, (44863/200000)⟩, ⟨128, true, (508539/1000000)⟩, ⟨258, true, (322691/1000000)⟩, ⟨89, true, (525327/1000000)⟩, ⟨18, true, (239301/500000)⟩, ⟨59, true, (86497/200000)⟩, ⟨15, true, (392503/1000000)⟩, ⟨39, true, (245093/500000)⟩, ⟨178, true, (23941/125000)⟩, ⟨256, true, (261029/1000000)⟩, ⟨569, true, (49297/200000)⟩, ⟨168, true, (6609/25000)⟩, ⟨156, true, (206503/1000000)⟩, ⟨578, true, (116193/1000000)⟩, ⟨189, true, (51377/500000)⟩, ⟨248, true, (38151/125000)⟩, ⟨28, true, (336947/1000000)⟩, ⟨267, true, (143403/1000000)⟩, ⟨14, true, (90109/200000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 22, 23, 32, 36, 37, 50, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [42, 16, 69, 70, 20, 6, 5], ⟨268, true, (353339/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [43, 17, 70, 71, 67, 18, 13], ⟨678, true, (110151/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [43, 16, 69, 72, 73, 13], ⟨36, true, (143709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [28, 60, 63, 67, 75, 0, 33], ⟨67, true, (101217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [43, 58, 30, 68, 23, 60, 55], ⟨478, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [33, 3, 63, 26, 11, 6], ⟨578, true, (116291/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [40, 18, 58, 59, 80, 79, 26], ⟨27, true, (150949/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [41, 19, 59, 60, 31, 66, 6], ⟨267, true, (143441/1000000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (143441/1000000)⟩, ⟨27, true, (150949/1000000)⟩, ⟨578, true, (116291/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨67, true, (101217/1000000)⟩, ⟨36, true, (143709/1000000)⟩, ⟨678, true, (110151/1000000)⟩, ⟨268, true, (353339/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [1, 74, 66], ⟨28, true, (336949/1000000)⟩⟩, ⟨.polynomial 61, [6, 78, 12], ⟨13, true, (210169/500000)⟩⟩, ⟨.polynomial 62, [7, 77, 12], ⟨39, true, (490477/1000000)⟩⟩, ⟨.polynomial 64, [80, 7, 11], ⟨17, true, (21451/62500)⟩⟩, ⟨.polynomial 67, [72, 70, 7], ⟨248, true, (305209/1000000)⟩⟩, ⟨.polynomial 68, [39, 71, 7], ⟨258, true, (322789/1000000)⟩⟩, ⟨.polynomial 69, [18, 72, 26], ⟨128, true, (508843/1000000)⟩⟩, ⟨.polynomial 71, [86, 82, 4, 85, 56], ⟨36, true, (23/160)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (23/160)⟩, ⟨128, true, (508843/1000000)⟩, ⟨258, true, (322789/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨17, true, (21451/62500)⟩, ⟨39, true, (490477/1000000)⟩, ⟨13, true, (210169/500000)⟩, ⟨28, true, (336949/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [89, 3, 7, 77, 51], ⟨24, true, (321671/1000000)⟩⟩, ⟨.polynomial 72, [90, 72, 27, 46, 60], ⟨125, true, (194917/500000)⟩⟩, ⟨.polynomial 12, [8, 77, 87, 47, 63], ⟨136, true, (36729/200000)⟩⟩, ⟨.polynomial 15, [88, 23, 7, 78, 64], ⟨167, true, (149033/1000000)⟩⟩, ⟨.polynomial 85, [79, 38, 5, 67, 53], ⟨129, true, (58491/500000)⟩⟩, ⟨.polynomial 17, [76, 68, 2, 69, 48], ⟨139, true, (2249/15625)⟩⟩, ⟨.polynomial 74, [71, 69, 70, 37, 49], ⟨189, true, (103001/1000000)⟩⟩, ⟨.polynomial 81, [9, 21, 81, 24, 51], ⟨578, true, (116311/1000000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (116311/1000000)⟩, ⟨189, true, (103001/1000000)⟩, ⟨139, true, (2249/15625)⟩, ⟨129, true, (58491/500000)⟩, ⟨167, true, (149033/1000000)⟩, ⟨136, true, (36729/200000)⟩, ⟨125, true, (194917/500000)⟩, ⟨24, true, (321671/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [73, 96, 9, 94, 10, 93, 61], ⟨68, true, (121293/1000000)⟩⟩, ⟨.polynomial 83, [7, 92, 84, 34, 38, 93, 69], ⟨156, true, (206743/1000000)⟩⟩, ⟨.polynomial 84, [85, 33, 25, 94, 11, 93, 70], ⟨168, true, (66197/250000)⟩⟩, ⟨.polynomial 75, [37, 14, 76, 10, 35, 89, 65], ⟨58, true, (321821/1000000)⟩⟩, ⟨.polynomial 26, [98, 7, 95, 10, 37, 87, 73], ⟨569, true, (246659/1000000)⟩⟩, ⟨.polynomial 76, [4, 8, 36, 88, 96, 14, 74], ⟨689, true, (311637/1000000)⟩⟩, ⟨.polynomial 82, [103, 31, 15, 100, 21, 4, 70], ⟨256, true, (261317/1000000)⟩⟩, ⟨.polynomial 32, [92, 97, 53, 89, 104, 26, 77], ⟨178, true, (191529/1000000)⟩⟩]
def state47 : List Endpoint := [⟨178, true, (191529/1000000)⟩, ⟨256, true, (261317/1000000)⟩, ⟨689, true, (311637/1000000)⟩, ⟨569, true, (246659/1000000)⟩, ⟨58, true, (321821/1000000)⟩, ⟨168, true, (66197/250000)⟩, ⟨156, true, (206743/1000000)⟩, ⟨68, true, (121293/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨178, true, (191529/1000000)⟩, ⟨256, true, (261317/1000000)⟩, ⟨689, true, (311637/1000000)⟩, ⟨569, true, (246659/1000000)⟩, ⟨58, true, (321821/1000000)⟩, ⟨168, true, (66197/250000)⟩, ⟨156, true, (206743/1000000)⟩, ⟨68, true, (121293/1000000)⟩, ⟨578, true, (116311/1000000)⟩, ⟨189, true, (103001/1000000)⟩, ⟨139, true, (2249/15625)⟩, ⟨167, true, (149033/1000000)⟩, ⟨136, true, (36729/200000)⟩, ⟨24, true, (321671/1000000)⟩, ⟨36, true, (23/160)⟩, ⟨248, true, (305209/1000000)⟩, ⟨28, true, (336949/1000000)⟩, ⟨267, true, (143441/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨67, true, (101217/1000000)⟩, ⟨369, true, (31721/125000)⟩, ⟨127, true, (44863/200000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 19, 23, 24, 27, 28, 34, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 78, [14, 64, 12], ⟨13, true, (84079/200000)⟩⟩, ⟨.polynomial 37, [15, 63, 21], ⟨39, true, (245259/500000)⟩⟩, ⟨.polynomial 40, [67, 66, 8], ⟨15, true, (392743/1000000)⟩⟩, ⟨.polynomial 41, [68, 65, 6], ⟨59, true, (432659/1000000)⟩⟩, ⟨.polynomial 42, [68, 23, 15], ⟨17, true, (1373/4000)⟩⟩, ⟨.polynomial 43, [69, 12, 10], ⟨18, true, (479081/1000000)⟩⟩, ⟨.polynomial 44, [13, 68, 8], ⟨89, true, (52593/100000)⟩⟩, ⟨.polynomial 46, [32, 61, 15], ⟨258, true, (322809/1000000)⟩⟩]
def state48 : List Endpoint := [⟨258, true, (322809/1000000)⟩, ⟨89, true, (52593/100000)⟩, ⟨18, true, (479081/1000000)⟩, ⟨17, true, (1373/4000)⟩, ⟨59, true, (432659/1000000)⟩, ⟨15, true, (392743/1000000)⟩, ⟨39, true, (245259/500000)⟩, ⟨13, true, (84079/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [29, 62, 8], ⟨128, true, (127211/250000)⟩⟩, ⟨.polynomial 50, [4, 52], ⟨127, true, (11221/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [53, 65, 74, 77, 9, 38], ⟨136, true, (9183/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [54, 66, 75, 78, 9, 33, 21], ⟨369, true, (253861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [55, 67, 76, 79, 16, 4, 58], ⟨568, true, (71531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [56, 68, 77, 80, 8, 3], ⟨167, true, (149069/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [54, 20, 78, 79, 30, 6, 5], ⟨268, true, (88363/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [55, 21, 79, 80, 76, 23, 15], ⟨678, true, (13771/125000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (13771/125000)⟩, ⟨268, true, (88363/250000)⟩, ⟨167, true, (149069/1000000)⟩, ⟨568, true, (71531/250000)⟩, ⟨369, true, (253861/1000000)⟩, ⟨136, true, (9183/50000)⟩, ⟨127, true, (11221/50000)⟩, ⟨128, true, (127211/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [55, 19, 78, 81, 82, 14], ⟨36, true, (35939/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [41, 70, 73, 76, 84, 0, 46], ⟨67, true, (12653/125000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [45, 2, 72, 35, 10, 5], ⟨578, true, (1818/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [52, 19, 68, 69, 42, 74, 4], ⟨267, true, (4483/31250)⟩⟩, ⟨.polynomial 61, [3, 84, 9], ⟨13, true, (6569/15625)⟩⟩, ⟨.polynomial 62, [4, 83, 9], ⟨39, true, (490617/1000000)⟩⟩, ⟨.polynomial 64, [86, 4, 8], ⟨17, true, (343293/1000000)⟩⟩, ⟨.polynomial 68, [48, 77, 4], ⟨258, true, (6457/20000)⟩⟩]
def state50 : List Endpoint := [⟨258, true, (6457/20000)⟩, ⟨17, true, (343293/1000000)⟩, ⟨39, true, (490617/1000000)⟩, ⟨13, true, (6569/15625)⟩, ⟨267, true, (4483/31250)⟩, ⟨578, true, (1818/15625)⟩, ⟨67, true, (12653/125000)⟩, ⟨36, true, (35939/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 69, [14, 78, 24], ⟨128, true, (508949/1000000)⟩⟩, ⟨.polynomial 71, [91, 87, 3, 90, 64], ⟨36, true, (14377/100000)⟩⟩, ⟨.polynomial 72, [94, 77, 23, 54, 67], ⟨125, true, (77987/200000)⟩⟩, ⟨.polynomial 12, [6, 82, 91, 55, 70], ⟨136, true, (36733/200000)⟩⟩, ⟨.polynomial 15, [92, 18, 5, 83, 71], ⟨167, true, (3727/25000)⟩⟩, ⟨.polynomial 85, [84, 38, 4, 73, 61], ⟨129, true, (2341/20000)⟩⟩, ⟨.polynomial 17, [81, 74, 2, 75, 56], ⟨139, true, (143941/1000000)⟩⟩, ⟨.polynomial 74, [77, 75, 76, 36, 57], ⟨189, true, (6443/62500)⟩⟩]
def state51 : List Endpoint := [⟨189, true, (6443/62500)⟩, ⟨139, true, (143941/1000000)⟩, ⟨129, true, (2341/20000)⟩, ⟨167, true, (3727/25000)⟩, ⟨136, true, (36733/200000)⟩, ⟨125, true, (77987/200000)⟩, ⟨36, true, (14377/100000)⟩, ⟨128, true, (508949/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 81, [8, 16, 86, 19, 59], ⟨578, true, (116361/1000000)⟩⟩, ⟨.polynomial 22, [79, 100, 8, 98, 9, 97, 69], ⟨68, true, (3791/31250)⟩⟩, ⟨.polynomial 83, [7, 96, 89, 30, 35, 97, 76], ⟨156, true, (4137/20000)⟩⟩, ⟨.polynomial 84, [90, 28, 20, 98, 10, 97, 77], ⟨168, true, (52989/200000)⟩⟩, ⟨.polynomial 75, [33, 51, 82, 49, 30, 93, 73], ⟨58, true, (161/500)⟩⟩, ⟨.polynomial 26, [102, 7, 99, 10, 33, 92, 80], ⟨569, true, (246749/1000000)⟩⟩, ⟨.polynomial 76, [4, 8, 31, 93, 100, 13, 81], ⟨689, true, (77963/250000)⟩⟩, ⟨.polynomial 82, [107, 26, 14, 104, 55, 4, 77], ⟨256, true, (65359/250000)⟩⟩]
def state52 : List Endpoint := [⟨256, true, (65359/250000)⟩, ⟨689, true, (77963/250000)⟩, ⟨569, true, (246749/1000000)⟩, ⟨58, true, (161/500)⟩, ⟨168, true, (52989/200000)⟩, ⟨156, true, (4137/20000)⟩, ⟨68, true, (3791/31250)⟩, ⟨578, true, (116361/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨256, true, (65359/250000)⟩, ⟨689, true, (77963/250000)⟩, ⟨569, true, (246749/1000000)⟩, ⟨58, true, (161/500)⟩, ⟨168, true, (52989/200000)⟩, ⟨156, true, (4137/20000)⟩, ⟨68, true, (3791/31250)⟩, ⟨578, true, (116361/1000000)⟩, ⟨189, true, (6443/62500)⟩, ⟨139, true, (143941/1000000)⟩, ⟨167, true, (3727/25000)⟩, ⟨136, true, (36733/200000)⟩, ⟨36, true, (14377/100000)⟩, ⟨128, true, (508949/1000000)⟩, ⟨267, true, (4483/31250)⟩, ⟨67, true, (12653/125000)⟩, ⟨369, true, (253861/1000000)⟩, ⟨178, true, (191529/1000000)⟩, ⟨24, true, (321671/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨28, true, (336949/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨239, true, (107979/500000)⟩, ⟨236, true, (148307/1000000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 20, 22, 28, 40, 53, 55, 56, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [12, 64, 11], ⟨13, true, (84087/200000)⟩⟩, ⟨.polynomial 37, [13, 63, 17], ⟨39, true, (490631/1000000)⟩⟩, ⟨.polynomial 40, [67, 66, 7], ⟨15, true, (7857/20000)⟩⟩, ⟨.polynomial 41, [68, 65, 5], ⟨59, true, (432749/1000000)⟩⟩, ⟨.polynomial 42, [68, 19, 14], ⟨17, true, (42913/125000)⟩⟩, ⟨.polynomial 43, [69, 11, 9], ⟨18, true, (479257/1000000)⟩⟩, ⟨.polynomial 44, [12, 68, 7], ⟨89, true, (131541/250000)⟩⟩, ⟨.polynomial 46, [32, 61, 14], ⟨258, true, (322859/1000000)⟩⟩]
def state53 : List Endpoint := [⟨258, true, (322859/1000000)⟩, ⟨89, true, (131541/250000)⟩, ⟨18, true, (479257/1000000)⟩, ⟨17, true, (42913/125000)⟩, ⟨59, true, (432749/1000000)⟩, ⟨15, true, (7857/20000)⟩, ⟨39, true, (490631/1000000)⟩, ⟨13, true, (84087/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [3, 51], ⟨127, true, (44891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [52, 64, 73, 76, 8, 37], ⟨136, true, (18367/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [53, 65, 74, 77, 8, 32, 19], ⟨369, true, (253893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [54, 66, 75, 78, 14, 3, 57], ⟨568, true, (35773/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [55, 67, 76, 79, 7, 3], ⟨167, true, (37273/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [53, 18, 77, 78, 33, 5, 26], ⟨268, true, (353497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [54, 19, 78, 79, 75, 21, 31], ⟨678, true, (4407/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [54, 17, 77, 80, 81, 13], ⟨36, true, (35943/250000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (35943/250000)⟩, ⟨678, true, (4407/40000)⟩, ⟨268, true, (353497/1000000)⟩, ⟨167, true, (37273/250000)⟩, ⟨568, true, (35773/125000)⟩, ⟨369, true, (253893/1000000)⟩, ⟨136, true, (18367/100000)⟩, ⟨127, true, (44891/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 69, 72, 75, 83, 0, 45], ⟨67, true, (101227/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [44, 2, 71, 31, 9, 5], ⟨578, true, (116377/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [51, 35, 67, 68, 41, 73, 4], ⟨267, true, (71731/500000)⟩⟩, ⟨.polynomial 61, [3, 83, 9], ⟨13, true, (210221/500000)⟩⟩, ⟨.polynomial 62, [4, 82, 9], ⟨39, true, (98133/200000)⟩⟩, ⟨.polynomial 64, [85, 4, 8], ⟨17, true, (343319/1000000)⟩⟩, ⟨.polynomial 68, [47, 76, 4], ⟨258, true, (2583/8000)⟩⟩, ⟨.polynomial 69, [14, 77, 40], ⟨128, true, (63623/125000)⟩⟩]
def state55 : List Endpoint := [⟨128, true, (63623/125000)⟩, ⟨258, true, (2583/8000)⟩, ⟨17, true, (343319/1000000)⟩, ⟨39, true, (98133/200000)⟩, ⟨13, true, (210221/500000)⟩, ⟨267, true, (71731/500000)⟩, ⟨578, true, (116377/1000000)⟩, ⟨67, true, (101227/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [90, 86, 3, 89, 63], ⟨36, true, (4493/31250)⟩⟩, ⟨.polynomial 72, [93, 76, 22, 53, 66], ⟨125, true, (19499/50000)⟩⟩, ⟨.polynomial 12, [6, 81, 90, 54, 69], ⟨136, true, (22959/125000)⟩⟩, ⟨.polynomial 15, [91, 18, 5, 82, 70], ⟨167, true, (18637/125000)⟩⟩, ⟨.polynomial 85, [83, 36, 4, 72, 60], ⟨129, true, (117073/1000000)⟩⟩, ⟨.polynomial 17, [80, 73, 2, 74, 55], ⟨139, true, (71971/500000)⟩⟩, ⟨.polynomial 74, [76, 74, 75, 34, 56], ⟨189, true, (103119/1000000)⟩⟩, ⟨.polynomial 86, [50, 77, 7, 79, 66], ⟨148, true, (148179/1000000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (148179/1000000)⟩, ⟨189, true, (103119/1000000)⟩, ⟨139, true, (71971/500000)⟩, ⟨129, true, (117073/1000000)⟩, ⟨167, true, (18637/125000)⟩, ⟨136, true, (22959/125000)⟩, ⟨125, true, (19499/50000)⟩, ⟨36, true, (4493/31250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨148, true, (148179/1000000)⟩, ⟨189, true, (103119/1000000)⟩, ⟨139, true, (71971/500000)⟩, ⟨129, true, (117073/1000000)⟩, ⟨167, true, (18637/125000)⟩, ⟨136, true, (22959/125000)⟩, ⟨125, true, (19499/50000)⟩, ⟨36, true, (4493/31250)⟩, ⟨128, true, (63623/125000)⟩, ⟨258, true, (2583/8000)⟩, ⟨267, true, (71731/500000)⟩, ⟨67, true, (101227/1000000)⟩, ⟨678, true, (4407/40000)⟩, ⟨268, true, (353497/1000000)⟩, ⟨568, true, (35773/125000)⟩, ⟨369, true, (253893/1000000)⟩, ⟨89, true, (131541/250000)⟩, ⟨18, true, (479257/1000000)⟩, ⟨59, true, (432749/1000000)⟩, ⟨15, true, (7857/20000)⟩, ⟨256, true, (65359/250000)⟩, ⟨178, true, (191529/1000000)⟩, ⟨24, true, (321671/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨28, true, (336949/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨239, true, (107979/500000)⟩, ⟨234, false, (598581/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨46, true, (95183/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 18, 20, 21, 25, 26, 28, 29, 32, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 81, [9, 12, 54, 14, 29], ⟨578, true, (116381/1000000)⟩⟩, ⟨.polynomial 22, [47, 68, 9, 66, 10, 65, 37], ⟨68, true, (60659/500000)⟩⟩, ⟨.polynomial 83, [8, 64, 57, 20, 22, 65, 44], ⟨156, true, (206899/1000000)⟩⟩, ⟨.polynomial 84, [58, 19, 16, 66, 11, 65, 45], ⟨168, true, (53001/200000)⟩⟩, ⟨.polynomial 75, [23, 27, 50, 26, 21, 61, 41], ⟨58, true, (40259/125000)⟩⟩, ⟨.polynomial 26, [70, 8, 67, 11, 23, 60, 48], ⟨569, true, (246791/1000000)⟩⟩, ⟨.polynomial 76, [4, 9, 22, 61, 68, 14, 49], ⟨689, true, (311933/1000000)⟩⟩, ⟨.polynomial 82, [75, 21, 15, 72, 31, 4, 45], ⟨256, true, (52297/200000)⟩⟩]
def state57 : List Endpoint := [⟨256, true, (52297/200000)⟩, ⟨689, true, (311933/1000000)⟩, ⟨569, true, (246791/1000000)⟩, ⟨58, true, (40259/125000)⟩, ⟨168, true, (53001/200000)⟩, ⟨156, true, (206899/1000000)⟩, ⟨68, true, (60659/500000)⟩, ⟨578, true, (116381/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [15, 72, 13], ⟨13, true, (13139/31250)⟩⟩, ⟨.polynomial 37, [16, 71, 24], ⟨39, true, (490669/1000000)⟩⟩, ⟨.polynomial 40, [75, 74, 7], ⟨15, true, (392899/1000000)⟩⟩, ⟨.polynomial 41, [76, 73, 5], ⟨59, true, (432791/1000000)⟩⟩, ⟨.polynomial 42, [76, 23, 16], ⟨17, true, (343323/1000000)⟩⟩, ⟨.polynomial 43, [77, 11, 9], ⟨18, true, (479323/1000000)⟩⟩, ⟨.polynomial 46, [42, 68, 13], ⟨258, true, (322879/1000000)⟩⟩, ⟨.polynomial 50, [2, 58], ⟨127, true, (56117/250000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (56117/250000)⟩, ⟨258, true, (322879/1000000)⟩, ⟨18, true, (479323/1000000)⟩, ⟨17, true, (343323/1000000)⟩, ⟨59, true, (432791/1000000)⟩, ⟨15, true, (392899/1000000)⟩, ⟨39, true, (490669/1000000)⟩, ⟨13, true, (13139/31250)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [59, 71, 80, 83, 7, 46], ⟨136, true, (91837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [60, 72, 81, 84, 7, 43, 19], ⟨369, true, (253903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [61, 73, 82, 85, 13, 3, 64], ⟨568, true, (4472/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [62, 74, 83, 86, 6, 3], ⟨167, true, (149101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [60, 17, 84, 85, 44, 5, 28], ⟨268, true, (176757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [61, 18, 85, 86, 82, 20, 42], ⟨678, true, (55089/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [61, 16, 84, 87, 88, 12], ⟨36, true, (143777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [50, 76, 79, 82, 90, 0, 54], ⟨67, true, (25307/250000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (25307/250000)⟩, ⟨36, true, (143777/1000000)⟩, ⟨678, true, (55089/500000)⟩, ⟨268, true, (176757/500000)⟩, ⟨167, true, (149101/1000000)⟩, ⟨568, true, (4472/15625)⟩, ⟨369, true, (253903/1000000)⟩, ⟨136, true, (91837/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨67, true, (25307/250000)⟩, ⟨36, true, (143777/1000000)⟩, ⟨678, true, (55089/500000)⟩, ⟨268, true, (176757/500000)⟩, ⟨167, true, (149101/1000000)⟩, ⟨568, true, (4472/15625)⟩, ⟨369, true, (253903/1000000)⟩, ⟨136, true, (91837/500000)⟩, ⟨127, true, (56117/250000)⟩, ⟨258, true, (322879/1000000)⟩, ⟨18, true, (479323/1000000)⟩, ⟨59, true, (432791/1000000)⟩, ⟨15, true, (392899/1000000)⟩, ⟨256, true, (52297/200000)⟩, ⟨689, true, (311933/1000000)⟩, ⟨148, true, (148179/1000000)⟩, ⟨189, true, (103119/1000000)⟩, ⟨267, true, (71731/500000)⟩, ⟨178, true, (191529/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨28, true, (336949/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨268, false, (267173/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 24, 25, 34, 45, 47, 48, 49, 52, 53, 54, 56, 57, 58, 59, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [23, 2, 42, 17, 9, 5], ⟨578, true, (29097/250000)⟩⟩, ⟨.polynomial 61, [2, 52, 8], ⟨13, true, (420451/1000000)⟩⟩, ⟨.polynomial 62, [3, 51, 8], ⟨39, true, (12267/25000)⟩⟩, ⟨.polynomial 64, [54, 3, 7], ⟨17, true, (343329/1000000)⟩⟩, ⟨.polynomial 68, [26, 46, 3], ⟨258, true, (161443/500000)⟩⟩, ⟨.polynomial 69, [13, 47, 23], ⟨128, true, (508997/1000000)⟩⟩, ⟨.polynomial 71, [59, 55, 3, 58, 35], ⟨36, true, (143779/1000000)⟩⟩, ⟨.polynomial 72, [62, 47, 19, 31, 38], ⟨125, true, (390001/1000000)⟩⟩]
def state60 : List Endpoint := [⟨125, true, (390001/1000000)⟩, ⟨36, true, (143779/1000000)⟩, ⟨128, true, (508997/1000000)⟩, ⟨258, true, (161443/500000)⟩, ⟨17, true, (343329/1000000)⟩, ⟨39, true, (12267/25000)⟩, ⟨13, true, (420451/1000000)⟩, ⟨578, true, (29097/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 12, [6, 51, 59, 32, 41], ⟨136, true, (7347/40000)⟩⟩, ⟨.polynomial 15, [60, 17, 5, 52, 42], ⟨167, true, (74551/500000)⟩⟩, ⟨.polynomial 85, [53, 26, 4, 44, 37], ⟨129, true, (117081/1000000)⟩⟩, ⟨.polynomial 87, [54, 25, 14, 45, 38], ⟨269, true, (63641/500000)⟩⟩, ⟨.polynomial 88, [32, 27, 22, 31, 40], ⟨48, true, (29223/125000)⟩⟩, ⟨.polynomial 81, [8, 15, 55, 18, 36], ⟨578, true, (116389/1000000)⟩⟩, ⟨.polynomial 83, [6, 63, 57, 25, 27, 64, 46], ⟨156, true, (5173/25000)⟩⟩, ⟨.polynomial 26, [67, 4, 64, 7, 26, 58, 48], ⟨569, true, (246809/1000000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (246809/1000000)⟩, ⟨156, true, (5173/25000)⟩, ⟨578, true, (116389/1000000)⟩, ⟨48, true, (29223/125000)⟩, ⟨269, true, (63641/500000)⟩, ⟨129, true, (117081/1000000)⟩, ⟨167, true, (74551/500000)⟩, ⟨136, true, (7347/40000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨569, true, (246809/1000000)⟩, ⟨156, true, (5173/25000)⟩, ⟨578, true, (116389/1000000)⟩, ⟨48, true, (29223/125000)⟩, ⟨269, true, (63641/500000)⟩, ⟨167, true, (74551/500000)⟩, ⟨136, true, (7347/40000)⟩, ⟨36, true, (143779/1000000)⟩, ⟨128, true, (508997/1000000)⟩, ⟨17, true, (343329/1000000)⟩, ⟨13, true, (420451/1000000)⟩, ⟨67, true, (25307/250000)⟩, ⟨178, true, (191529/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨28, true, (336949/1000000)⟩, ⟨478, true, (119209/1000000)⟩, ⟨257, true, (56749/500000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨15, false, (41580/63001)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 14, 16, 34, 35, 36, 37, 38, 41, 42, 44, 46, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 89, [10, 27, 25, 14, 9, 30, 19], ⟨37, true, (121963/1000000)⟩⟩, ⟨.polynomial 35, [39, 35, 5], ⟨29, true, (156641/500000)⟩⟩, ⟨.polynomial 78, [9, 38, 8], ⟨13, true, (210227/500000)⟩⟩, ⟨.polynomial 90, [2, 36, 27], ⟨38, true, (307963/1000000)⟩⟩, ⟨.polynomial 41, [41, 38, 4], ⟨59, true, (432809/1000000)⟩⟩, ⟨.polynomial 42, [41, 16, 10], ⟨17, true, (34333/100000)⟩⟩, ⟨.polynomial 46, [22, 33, 8], ⟨258, true, (322887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [27, 8, 43, 44, 21, 0, 15], ⟨268, true, (4419/12500)⟩⟩]
def state62 : List Endpoint := [⟨268, true, (4419/12500)⟩, ⟨258, true, (322887/1000000)⟩, ⟨17, true, (34333/100000)⟩, ⟨59, true, (432809/1000000)⟩, ⟨38, true, (307963/1000000)⟩, ⟨13, true, (210227/500000)⟩, ⟨29, true, (156641/500000)⟩, ⟨37, true, (121963/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [28, 9, 44, 45, 41, 10, 20], ⟨678, true, (110179/1000000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (110179/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-336949/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-156641/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-307963/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-210227/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-29223/125000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-432809/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((168153/1000000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((168153/1000000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-7347/40000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-119209/1000000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-34333/100000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-191529/1000000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-110179/1000000),[])]
def factor23 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-4419/12500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (336949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((336949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (156641/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((156641/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (307963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((307963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (210227/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((210227/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (29223/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((29223/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (432809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((432809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (168153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((168153/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (168153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((168153/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (7347/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((7347/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (34333/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((34333/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (191529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((191529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (110179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((110179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (4419/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((4419/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125051/1000000),(283293/1000000)), ((423013/1000000),(22993/50000)), ((344799/500000),(167083/200000)), ((796887/1000000),(220/251)), ((618173/1000000),(105987/125000)), ((813021/1000000),(871571/1000000)), ((13999/100000),(80739/500000)), ((363287/1000000),(404013/1000000)), ((621119/1000000),(319367/500000)), ((265157/1000000),(137657/500000)), ((490037/500000),1), ((311439/1000000),(172729/500000)), ((123761/1000000),(381827/1000000)), ((869059/1000000),1)]

def box0 : Box := [((125051/1000000),(283293/1000000)), ((74257/200000),(470329/1000000)), ((69941/125000),(220/251)), ((545223/1000000),(220/251)), ((529671/1000000),(220/251)), ((179563/250000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((702049/1000000),1), ((311439/1000000),(31657/55000)), ((31/251),(101369/200000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125051/1000000)⟩, ⟨1,1,true,(28947/200000)⟩, ⟨2,0,false,(283293/1000000)⟩, ⟨2,1,true,(74257/200000)⟩, ⟨2,5,true,(179563/250000)⟩, ⟨3,11,true,(311439/1000000)⟩, ⟨4,2,true,(69941/125000)⟩, ⟨5,3,true,(545223/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125051/1000000),(283293/1000000)), ((74257/200000),(22993/50000)), ((344799/500000),(220/251)), ((796887/1000000),(220/251)), ((618173/1000000),(220/251)), ((179563/250000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((702049/1000000),1), ((311439/1000000),(31657/55000)), ((123761/1000000),(381827/1000000)), ((371067/500000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(618173/1000000)⟩, ⟨6,12,false,(381827/1000000)⟩, ⟨6,13,true,(371067/500000)⟩, ⟨7,12,true,(123761/1000000)⟩, ⟨8,2,true,(344799/500000)⟩, ⟨8,3,true,(276123/500000)⟩, ⟨9,1,false,(22993/50000)⟩, ⟨9,3,true,(796887/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125051/1000000),(283293/1000000)), ((74257/200000),(22993/50000)), ((344799/500000),(167083/200000)), ((796887/1000000),(220/251)), ((618173/1000000),(105987/125000)), ((179563/250000),(871571/1000000)), ((31/251),(208637/500000)), ((88279/250000),(20061/31250)), ((603/1600),(842851/1000000)), ((31/251),(514237/1000000)), ((942897/1000000),1), ((311439/1000000),(195523/500000)), ((123761/1000000),(381827/1000000)), ((869059/1000000),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(942897/1000000)⟩, ⟨9,11,false,(195523/500000)⟩, ⟨10,2,false,(167083/200000)⟩, ⟨11,4,false,(105987/125000)⟩, ⟨12,13,true,(820983/1000000)⟩, ⟨13,5,false,(871571/1000000)⟩, ⟨13,13,true,(869059/1000000)⟩, ⟨14,7,false,(20061/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125051/1000000),(283293/1000000)), ((74257/200000),(22993/50000)), ((344799/500000),(167083/200000)), ((796887/1000000),(220/251)), ((618173/1000000),(105987/125000)), ((179563/250000),(871571/1000000)), ((62289/500000),(4472/15625)), ((88279/250000),(521741/1000000)), ((459907/1000000),(98629/125000)), ((100187/500000),(229523/500000)), ((942897/1000000),1), ((311439/1000000),(195523/500000)), ((123761/1000000),(381827/1000000)), ((869059/1000000),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(62289/500000)⟩, ⟨16,6,false,(96649/250000)⟩, ⟨17,6,false,(4472/15625)⟩, ⟨17,7,false,(521741/1000000)⟩, ⟨18,9,true,(100187/500000)⟩, ⟨19,8,false,(98629/125000)⟩, ⟨20,8,true,(459907/1000000)⟩, ⟨21,9,false,(229523/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125051/1000000),(283293/1000000)), ((423013/1000000),(22993/50000)), ((344799/500000),(167083/200000)), ((796887/1000000),(220/251)), ((618173/1000000),(105987/125000)), ((813021/1000000),(871571/1000000)), ((13999/100000),(278133/1000000)), ((363287/1000000),(521741/1000000)), ((621119/1000000),(98629/125000)), ((100187/500000),(137657/500000)), ((942897/1000000),1), ((311439/1000000),(195523/500000)), ((123761/1000000),(381827/1000000)), ((869059/1000000),1)]
def cutGroup4 : List Cut := [⟨22,9,false,(345821/1000000)⟩, ⟨23,6,false,(278133/1000000)⟩, ⟨23,7,true,(363287/1000000)⟩, ⟨24,6,true,(13999/100000)⟩, ⟨25,9,false,(137657/500000)⟩, ⟨26,8,true,(621119/1000000)⟩, ⟨27,1,true,(423013/1000000)⟩, ⟨27,5,true,(813021/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨27,6,false,(80739/500000)⟩, ⟨27,7,false,(404013/1000000)⟩, ⟨28,8,false,(319367/500000)⟩, ⟨28,9,true,(265157/1000000)⟩, ⟨28,10,true,(490037/500000)⟩, ⟨28,11,false,(172729/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor29.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor29 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBQR hCFQ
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  exact coordinate_false p hbox hs hstate63


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBQR hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmpmp
