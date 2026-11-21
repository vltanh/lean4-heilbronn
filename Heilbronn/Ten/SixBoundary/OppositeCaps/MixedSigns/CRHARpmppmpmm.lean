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

/-! The scalar contradiction of the HA/CR route Rpmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmpmm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (3,5,7) false] ++ base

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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (2,7,8) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht10 (by rfl)
  let tb22 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: tb18
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨168, false, (84237837781/173252750000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨456, false, (24863030617069/50200000000000)⟩, ⟨145, false, (23389461/50200000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (82752410841909/125500000000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,6) true (24863030617069/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((24863030617069/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (23389461/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23389461/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,6,8) false (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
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
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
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
    cap_seed hs (0,2,5) true (82752410841909/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((82752410841909/125500000000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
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
def rel : Relation := Relation.plucker ⟨0,2,1,6,8⟩
def clause : Clause := [[(-1,[12, 68]), (1,[26, 18]), (-1,[28, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(1,[12, 146]), (-1,[14, 126]), (-1,[16, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (1,[457, 38]), (-1,[357, 48]), (-1,[347, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 0 3 6 9
def clause : Clause := [[(-1,[36, 129]), (1,[369, 12]), (-1,[69, 123]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(1,[27, 358]), (-1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (1,[279, 35]), (-1,[79, 235]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(1,[47, 358]), (-1,[478, 35]), (-1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 5 2 1 7 8
def clause : Clause := [[(1,[127, 358]), (-1,[178, 235]), (-1,[278, 135]), (-1,[128, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [[(1,[12, 367]), (-1,[126, 37]), (-1,[16, 237]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 7 4 5 6 9
def clause : Clause := [[(1,[456, 379]), (-1,[569, 347]), (-1,[469, 357]), (-1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 1 0 2 7 8
def clause : Clause := [[(-1,[27, 158]), (-1,[278, 15]), (-1,[78, 125]), (1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (-1,[123, 56]), (1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(1,[24, 789]), (-1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,5,8)
def clause : Clause := [[(-1,[35]), (1,[58]), (1,[38]), (-1,[358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1868689/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (-1,[128, 169]), (1,[129, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (-1,[56, 268]), (1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(1,[237, 147]), (-1,[247, 137]), (-1,[127, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(-1,[257, 178]), (1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨8,4,5,1,7⟩
def clause : Clause := [[(-1,[458, 178]), (1,[148, 578]), (-1,[478, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(1,[135, 68]), (-1,[158, 36]), (-1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (-1,[389, 56]), (1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 7 0 4 1 8
def clause : Clause := [[(-1,[14, 278]), (-1,[148, 27]), (-1,[18, 247]), (1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 5 2 7 8 9
def clause : Clause := [[(-1,[278, 359]), (-1,[789, 235]), (-1,[289, 357]), (1,[279, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(1,[147, 358]), (-1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 7 0 5 1 8
def clause : Clause := [[(-1,[15, 378]), (-1,[158, 37]), (-1,[18, 357]), (1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 7 2 4 5 1
def clause : Clause := [[(1,[245, 137]), (-1,[145, 237]), (-1,[125, 347]), (-1,[124, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 6 0 2 1 8
def clause : Clause := [[(-1,[12, 568]), (-1,[128, 56]), (1,[18, 256]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 9 0 2 7 8
def clause : Clause := [[(-1,[27, 589]), (-1,[278, 59]), (-1,[78, 259]), (1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (-1,[46]), (1,[26]), (1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (-1,[56]), (1,[26]), (1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (9,5,4,8,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

namespace C125
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(-1,[26, 468]), (-1,[46, 268]), (1,[68, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (-1,[16, 568]), (1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (1,[127, 378]), (-1,[278, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨8,4,5,7,9⟩
def clause : Clause := [[(-1,[458, 789]), (-1,[478, 589]), (1,[489, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (-1,[126, 58]), (1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (-1,[169, 28]), (1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 2 1 3 5 7 8
def clause : Clause := [[(-1,[357, 128]), (-1,[578, 123]), (-1,[378, 125]), (1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 7 5 1 6 8
def clause : Clause := [[(-1,[156, 278]), (-1,[168, 257]), (1,[568, 127]), (-1,[158, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 5 0 2 1 8
def clause : Clause := [[(-1,[12, 358]), (1,[128, 35]), (-1,[18, 235]), (-1,[28, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 7 2 5 1 8
def clause : Clause := [[(-1,[125, 378]), (-1,[158, 237]), (-1,[128, 357]), (1,[258, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 7 2 1 6 8
def clause : Clause := [[(-1,[126, 378]), (-1,[168, 237]), (-1,[268, 137]), (1,[128, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(1,[145, 379]), (-1,[159, 347]), (-1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (1,[128, 57]), (-1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 1 8 2 3 5 7
def clause : Clause := [[(-1,[235, 178]), (-1,[357, 128]), (1,[257, 138]), (-1,[237, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 7 8 0 2 5 1
def clause : Clause := [[(1,[25, 178]), (-1,[125, 78]), (-1,[15, 278]), (-1,[12, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 7 8 2 4 5 6
def clause : Clause := [[(-1,[245, 678]), (-1,[456, 278]), (-1,[256, 478]), (1,[246, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(1,[57]), (-1,[78]), (-1,[58]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨0,2,4,5,8⟩
def clause : Clause := [[(1,[24, 58]), (-1,[25, 48]), (-1,[28, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [[(1,[24, 68]), (-1,[26, 48]), (-1,[28, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨0,5,1,6,7⟩
def clause : Clause := [[(1,[15, 67]), (-1,[56, 17]), (-1,[57, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨2,0,4,5,8⟩
def clause : Clause := [[(1,[24, 258]), (-1,[25, 248]), (-1,[28, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [[(-1,[12, 278]), (1,[27, 128]), (-1,[28, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (-1,[125, 357]), (1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,0,2,3,1⟩
def clause : Clause := [[(-1,[27, 137]), (1,[37, 127]), (-1,[17, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(-1,[27, 157]), (1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (1,[57, 147]), (-1,[17, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause]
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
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
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C124.terms (by
      have h := p.upper_area.1
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 64, 50], ⟨26, false, (168153/1000000)⟩⟩, ⟨.polynomial 0, [29, 76, 51], ⟨16, false, (168153/1000000)⟩⟩, ⟨.polynomial 1, [29, 61, 50], ⟨27, false, (331253/1000000)⟩⟩, ⟨.polynomial 2, [22, 68, 67], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 3, [81, 70, 80, 75, 28], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 4, [0, 69, 81, 70, 4], ⟨15, true, (149943/500000)⟩⟩, ⟨.polynomial 5, [1, 66, 79, 71, 5], ⟨59, true, (149943/500000)⟩⟩, ⟨.polynomial 6, [83, 68, 81, 71, 6], ⟨18, true, (308611/1000000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (308611/1000000)⟩, ⟨59, true, (149943/500000)⟩, ⟨15, true, (149943/500000)⟩, ⟨25, true, (32903/125000)⟩, ⟨156, false, (47399/100000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨16, false, (168153/1000000)⟩, ⟨26, false, (168153/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [79, 72, 78, 73, 27], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 8, [86, 65, 85, 66, 39], ⟨123, true, (97799/500000)⟩⟩, ⟨.polynomial 9, [87, 63, 83, 67, 40], ⟨239, true, (20173/125000)⟩⟩, ⟨.polynomial 10, [87, 65, 85, 67, 41], ⟨128, true, (175239/500000)⟩⟩, ⟨.polynomial 11, [84, 54, 83, 57, 23], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 12, [70, 56, 3, 60, 23], ⟨235, true, (230863/1000000)⟩⟩, ⟨.polynomial 13, [71, 56, 0, 59, 25], ⟨237, true, (100817/1000000)⟩⟩, ⟨.polynomial 14, [61, 57, 60, 58, 26], ⟨137, true, (105169/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (105169/500000)⟩, ⟨237, true, (100817/1000000)⟩, ⟨235, true, (230863/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨128, true, (175239/500000)⟩, ⟨239, true, (20173/125000)⟩, ⟨123, true, (97799/500000)⟩, ⟨36, true, (2279/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [62, 54, 60, 55, 27], ⟨148, true, (5201/40000)⟩⟩, ⟨.polynomial 16, [88, 54, 10, 64, 24], ⟨45, true, (176533/1000000)⟩⟩, ⟨.polynomial 16, [89, 55, 11, 65, 40], ⟨359, true, (200991/1000000)⟩⟩, ⟨.polynomial 17, [90, 52, 13, 60, 28], ⟨58, true, (61043/250000)⟩⟩, ⟨.polynomial 18, [61, 57, 1, 58, 31], ⟨589, true, (9491/100000)⟩⟩, ⟨.polynomial 19, [91, 71, 85, 11, 49], ⟨136, true, (31157/250000)⟩⟩, ⟨.polynomial 20, [98, 6, 85, 12, 46], ⟨127, true, (85801/500000)⟩⟩, ⟨.polynomial 21, [91, 73, 87, 79, 51], ⟨146, true, (43463/200000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (43463/200000)⟩, ⟨127, true, (85801/500000)⟩, ⟨136, true, (31157/250000)⟩, ⟨589, true, (9491/100000)⟩, ⟨58, true, (61043/250000)⟩, ⟨359, true, (200991/1000000)⟩, ⟨45, true, (176533/1000000)⟩, ⟨148, true, (5201/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [18, 74, 88, 76, 52], ⟨156, true, (171479/1000000)⟩⟩, ⟨.polynomial 23, [81, 56, 75, 61, 26], ⟨129, true, (113999/1000000)⟩⟩, ⟨.polynomial 24, [69, 57, 4, 58, 22], ⟨139, true, (128377/1000000)⟩⟩, ⟨.polynomial 25, [91, 76, 88, 77, 26], ⟨168, true, (205741/1000000)⟩⟩, ⟨.polynomial 26, [103, 59, 88, 78, 26], ⟨269, true, (10287/100000)⟩⟩, ⟨.polynomial 27, [90, 0, 89, 78, 28], ⟨689, true, (211199/1000000)⟩⟩, ⟨.polynomial 28, [93, 78, 89, 7, 27], ⟨178, true, (126507/1000000)⟩⟩, ⟨.polynomial 29, [105, 14, 23, 85, 44], ⟨48, true, (72903/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (72903/500000)⟩, ⟨178, true, (126507/1000000)⟩, ⟨689, true, (211199/1000000)⟩, ⟨269, true, (10287/100000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨139, true, (128377/1000000)⟩, ⟨129, true, (113999/1000000)⟩, ⟨156, true, (171479/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [65, 107, 20, 97, 83, 96, 46], ⟨68, true, (98541/1000000)⟩⟩, ⟨.polynomial 31, [80, 97, 72, 24, 79, 98, 42], ⟨46, true, (102327/1000000)⟩⟩, ⟨.polynomial 32, [81, 93, 76, 2, 79, 14, 57], ⟨457, true, (55353/500000)⟩⟩, ⟨.polynomial 33, [26, 9, 95, 25, 104, 85, 63], ⟨369, true, (40327/250000)⟩⟩, ⟨.polynomial 34, [2, 10, 96, 92, 103, 86, 64], ⟨469, true, (250253/1000000)⟩⟩, ⟨.polynomial 35, [102, 11, 97, 89, 30, 87, 65], ⟨569, true, (40283/200000)⟩⟩, ⟨.polynomial 36, [88, 109, 102, 24, 113, 81, 66], ⟨356, true, (169403/500000)⟩⟩, ⟨.polynomial 37, [87, 110, 98, 25, 113, 81, 47], ⟨27, true, (205551/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (205551/1000000)⟩, ⟨356, true, (169403/500000)⟩, ⟨569, true, (40283/200000)⟩, ⟨469, true, (250253/1000000)⟩, ⟨369, true, (40327/250000)⟩, ⟨457, true, (55353/500000)⟩, ⟨46, true, (102327/1000000)⟩, ⟨68, true, (98541/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [88, 111, 99, 26, 114, 82, 37], ⟨358, true, (291851/1000000)⟩⟩, ⟨.polynomial 38, [1, 22, 99, 27, 114, 83, 66], ⟨279, true, (6009/40000)⟩⟩, ⟨.polynomial 39, [77, 113, 101, 89, 10, 84, 50], ⟨47, true, (47183/250000)⟩⟩, ⟨.polynomial 40, [12, 29, 91, 86, 31, 85, 51], ⟨127, true, (236131/1000000)⟩⟩, ⟨.polynomial 41, [94, 31, 108, 29, 119, 28, 72], ⟨367, true, (25359/200000)⟩⟩, ⟨.polynomial 42, [7, 90, 8, 87, 82, 0, 47], ⟨379, true, (108619/1000000)⟩⟩, ⟨.polynomial 43, [6, 79, 94, 40, 105, 98, 73], ⟨157, true, (107601/500000)⟩⟩, ⟨.polynomial 44, [124, 22, 37, 112, 123, 8, 71], ⟨256, true, (3899/20000)⟩⟩]
def state5 : List Endpoint := [⟨256, true, (3899/20000)⟩, ⟨157, true, (107601/500000)⟩, ⟨379, true, (108619/1000000)⟩, ⟨367, true, (25359/200000)⟩, ⟨127, true, (236131/1000000)⟩, ⟨47, true, (47183/250000)⟩, ⟨279, true, (6009/40000)⟩, ⟨358, true, (291851/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨256, true, (3899/20000)⟩, ⟨157, true, (107601/500000)⟩, ⟨379, true, (108619/1000000)⟩, ⟨127, true, (236131/1000000)⟩, ⟨47, true, (47183/250000)⟩, ⟨279, true, (6009/40000)⟩, ⟨358, true, (291851/1000000)⟩, ⟨27, true, (205551/1000000)⟩, ⟨569, true, (40283/200000)⟩, ⟨469, true, (250253/1000000)⟩, ⟨369, true, (40327/250000)⟩, ⟨457, true, (55353/500000)⟩, ⟨46, true, (102327/1000000)⟩, ⟨68, true, (98541/1000000)⟩, ⟨689, true, (211199/1000000)⟩, ⟨168, true, (205741/1000000)⟩, ⟨139, true, (128377/1000000)⟩, ⟨156, true, (171479/1000000)⟩, ⟨146, true, (43463/200000)⟩, ⟨589, true, (9491/100000)⟩, ⟨45, true, (176533/1000000)⟩, ⟨148, true, (5201/40000)⟩, ⟨137, true, (105169/500000)⟩, ⟨237, true, (100817/1000000)⟩, ⟨235, true, (230863/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨239, true, (20173/125000)⟩, ⟨123, true, (97799/500000)⟩, ⟨36, true, (2279/20000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨145, false, (23389461/50200000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨25, false, (82752410841909/125500000000000)⟩, ⟨24, false, (82676910341909/125500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (26810539/50200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23, 24, 27, 30, 31, 32, 33, 34, 35, 37, 38, 39, 45, 47, 48, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 107, 108, 110, 112, 113, 115, 116, 119, 121, 123, 124, 125] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [79, 1, 78, 67, 27, 11, 37], ⟨257, true, (151411/1000000)⟩⟩, ⟨.polynomial 46, [79, 81, 87, 73, 91, 62, 57], ⟨178, true, (39053/250000)⟩⟩, ⟨.polynomial 47, [77, 82, 87, 74, 90, 63, 58], ⟨789, true, (60999/500000)⟩⟩, ⟨.polynomial 48, [74, 1, 68, 69, 71, 64, 40], ⟨578, true, (119029/1000000)⟩⟩, ⟨.polynomial 49, [11, 84, 76], ⟨28, true, (391551/1000000)⟩⟩, ⟨.polynomial 50, [30, 9, 74], ⟨34, true, (226713/500000)⟩⟩, ⟨.polynomial 51, [93, 56, 12], ⟨58, true, (259541/1000000)⟩⟩, ⟨.polynomial 52, [35, 88, 17], ⟨39, true, (184129/500000)⟩⟩]
def state6 : List Endpoint := [⟨39, true, (184129/500000)⟩, ⟨58, true, (259541/1000000)⟩, ⟨34, true, (226713/500000)⟩, ⟨28, true, (391551/1000000)⟩, ⟨578, true, (119029/1000000)⟩, ⟨789, true, (60999/500000)⟩, ⟨178, true, (39053/250000)⟩, ⟨257, true, (151411/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [20, 91, 26], ⟨14, true, (206321/500000)⟩⟩, ⟨.polynomial 54, [21, 90, 18], ⟨49, true, (22279/50000)⟩⟩, ⟨.polynomial 55, [94, 93, 27], ⟨15, true, (357479/1000000)⟩⟩, ⟨.polynomial 56, [95, 92, 19], ⟨59, true, (77483/200000)⟩⟩, ⟨.polynomial 57, [95, 25, 27], ⟨18, true, (198641/500000)⟩⟩, ⟨.polynomial 58, [26, 94, 27], ⟨89, true, (20137/50000)⟩⟩, ⟨.polynomial 59, [37, 91, 83], ⟨234, true, (286817/1000000)⟩⟩, ⟨.polynomial 60, [14, 87, 11], ⟨258, true, (4543/12500)⟩⟩]
def state7 : List Endpoint := [⟨258, true, (4543/12500)⟩, ⟨234, true, (286817/1000000)⟩, ⟨89, true, (20137/50000)⟩, ⟨18, true, (198641/500000)⟩, ⟨59, true, (77483/200000)⟩, ⟨15, true, (357479/1000000)⟩, ⟨49, true, (22279/50000)⟩, ⟨14, true, (206321/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [19, 88, 14], ⟨128, true, (485343/1000000)⟩⟩, ⟨.polynomial 62, [89, 22, 14], ⟨289, true, (365223/1000000)⟩⟩, ⟨.polynomial 63, [87, 85, 29], ⟨345, true, (148353/500000)⟩⟩, ⟨.polynomial 64, [7, 71], ⟨259, true, (101431/500000)⟩⟩, ⟨.polynomial 65, [5], ⟨123, true, (286817/1000000)⟩⟩, ⟨.polynomial 66, [10], ⟨13, true, (357479/1000000)⟩⟩, ⟨.polynomial 67, [3], ⟨135, false, (351647/500000)⟩⟩, ⟨.polynomial 68, [], ⟨23, false, (249/1000)⟩⟩]
def state8 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨135, false, (351647/500000)⟩, ⟨13, true, (357479/1000000)⟩, ⟨123, true, (286817/1000000)⟩, ⟨259, true, (101431/500000)⟩, ⟨345, true, (148353/500000)⟩, ⟨289, true, (365223/1000000)⟩, ⟨128, true, (485343/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,8, true⟩, [79, 98, 108, 114, 20, 69], ⟨68, false, (2547/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, true⟩, [80, 99, 109, 115, 82, 68], ⟨246, false, (589157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,5, true⟩, [81, 100, 110, 116, 82, 68], ⟨256, false, (565497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, true⟩, [82, 101, 111, 117, 81, 68], ⟨268, false, (267173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [83, 102, 112, 118, 23, 14, 99], ⟨346, true, (395497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [84, 103, 113, 119, 117, 54, 98], ⟨356, true, (96949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [85, 104, 114, 120, 9, 10], ⟨136, true, (169191/1000000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (169191/1000000)⟩, ⟨356, true, (96949/250000)⟩, ⟨346, true, (395497/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨256, false, (565497/1000000)⟩, ⟨246, false, (589157/1000000)⟩, ⟨68, false, (2547/10000)⟩, ⟨238, false, (249/1000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [86, 105, 115, 121, 24, 58, 48], ⟨369, true, (200037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [87, 106, 116, 122, 24, 111], ⟨146, true, (252409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [88, 107, 117, 123, 23, 108], ⟨156, true, (93301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [89, 108, 118, 124, 28, 19, 94], ⟨568, true, (280439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [90, 109, 119, 125, 23, 19], ⟨168, true, (7243/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,3, true⟩, [90, 109, 117, 44, 128, 87], ⟨37, false, (42897/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [91, 110, 118, 45, 92, 82], ⟨17, false, (109179/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,3, true⟩, [92, 111, 119, 46, 15, 14], ⟨237, false, (204231/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨168, true, (7243/31250)⟩, ⟨568, true, (280439/1000000)⟩, ⟨156, true, (93301/500000)⟩, ⟨146, true, (252409/1000000)⟩, ⟨369, true, (200037/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [93, 112, 120, 47, 130, 80], ⟨127, false, (9747/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 3,1, false⟩, [94, 113, 121, 48, 19, 20, 76], ⟨137, false, (8151/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [95, 114, 122, 49, 33, 120, 63], ⟨147, true, (32011/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [96, 115, 123, 50, 30, 26], ⟨178, true, (39673/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [97, 116, 124, 51, 30, 26], ⟨789, true, (34519/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [96, 13, 128, 73, 65, 26, 110], ⟨456, true, (32301/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [96, 112, 126, 71, 66, 27, 110], ⟨457, true, (70267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [97, 113, 127, 72, 36, 115, 106], ⟨157, true, (311453/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (311453/1000000)⟩, ⟨457, true, (70267/500000)⟩, ⟨456, true, (32301/200000)⟩, ⟨789, true, (34519/250000)⟩, ⟨178, true, (39673/250000)⟩, ⟨147, true, (32011/125000)⟩, ⟨137, false, (8151/25000)⟩, ⟨127, false, (9747/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨157, true, (311453/1000000)⟩, ⟨457, true, (70267/500000)⟩, ⟨456, true, (32301/200000)⟩, ⟨789, true, (34519/250000)⟩, ⟨178, true, (39673/250000)⟩, ⟨147, true, (32011/125000)⟩, ⟨137, false, (8151/25000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨168, true, (7243/31250)⟩, ⟨568, true, (280439/1000000)⟩, ⟨156, true, (93301/500000)⟩, ⟨146, true, (252409/1000000)⟩, ⟨369, true, (200037/1000000)⟩, ⟨136, true, (169191/1000000)⟩, ⟨356, true, (96949/250000)⟩, ⟨346, true, (395497/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨256, false, (565497/1000000)⟩, ⟨246, false, (589157/1000000)⟩, ⟨68, false, (2547/10000)⟩, ⟨135, false, (351647/500000)⟩, ⟨123, true, (286817/1000000)⟩, ⟨259, true, (101431/500000)⟩, ⟨345, true, (148353/500000)⟩, ⟨289, true, (365223/1000000)⟩, ⟨128, true, (485343/1000000)⟩, ⟨258, true, (4543/12500)⟩, ⟨234, true, (286817/1000000)⟩, ⟨59, true, (77483/200000)⟩, ⟨49, true, (22279/50000)⟩, ⟨39, true, (184129/500000)⟩, ⟨34, true, (226713/500000)⟩, ⟨28, true, (391551/1000000)⟩, ⟨578, true, (119029/1000000)⟩, ⟨257, true, (151411/1000000)⟩, ⟨256, true, (3899/20000)⟩, ⟨379, true, (108619/1000000)⟩, ⟨127, true, (236131/1000000)⟩, ⟨47, true, (47183/250000)⟩, ⟨27, true, (205551/1000000)⟩, ⟨569, true, (40283/200000)⟩, ⟨469, true, (250253/1000000)⟩, ⟨46, true, (102327/1000000)⟩, ⟨68, true, (98541/1000000)⟩, ⟨589, true, (9491/100000)⟩, ⟨137, true, (105169/500000)⟩, ⟨235, true, (230863/1000000)⟩, ⟨239, true, (20173/125000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨145, false, (23389461/50200000)⟩, ⟨389, false, (69/100)⟩, ⟨368, false, (371374867742899/690250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (126086099/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 33, 36, 38, 40, 42, 43, 44, 47, 48, 50, 51, 52, 55, 56, 57, 60, 61, 67, 70, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 124, 125, 126, 128, 129, 130, 131, 132, 135, 137, 138, 139] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [70, 14, 98, 45, 103, 30, 24], ⟨236, true, (35819/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [69, 14, 99, 100, 43, 38, 41], ⟨267, true, (5583/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [70, 15, 100, 101, 37, 31, 30], ⟨268, true, (77713/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [71, 16, 101, 102, 98, 39, 7], ⟨678, true, (26481/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 47, 100, 103, 104, 37], ⟨36, true, (1977/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [72, 48, 101, 104, 75, 89, 86], ⟨146, false, (510271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [73, 49, 102, 105, 74, 83], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [26, 3, 96, 5, 36, 19], ⟨578, true, (120853/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (120853/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨36, true, (1977/15625)⟩, ⟨678, true, (26481/250000)⟩, ⟨268, true, (77713/200000)⟩, ⟨267, true, (5583/31250)⟩, ⟨236, true, (35819/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [68, 9, 94, 96, 42, 108], ⟨37, true, (194391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [69, 10, 95, 97, 4, 54, 108], ⟨67, true, (52431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, false⟩, [70, 11, 96, 98, 40, 59], ⟨237, true, (51181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [71, 12, 97, 99, 35, 105, 102], ⟨127, true, (175841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,6, true⟩, [72, 13, 98, 100, 30, 29], ⟨367, true, (154883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, true⟩, [73, 14, 99, 101, 72, 97], ⟨147, false, (63181/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, true⟩, [74, 15, 100, 102, 37, 68], ⟨157, false, (258647/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,8, false⟩, [75, 16, 101, 103, 73, 98], ⟨578, false, (13297/50000)⟩⟩]
def state13 : List Endpoint := [⟨578, false, (13297/50000)⟩, ⟨157, false, (258647/500000)⟩, ⟨147, false, (63181/125000)⟩, ⟨367, true, (154883/1000000)⟩, ⟨127, true, (175841/500000)⟩, ⟨237, true, (51181/500000)⟩, ⟨67, true, (52431/500000)⟩, ⟨37, true, (194391/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [76, 17, 102, 104, 32, 30, 29], ⟨167, true, (5909/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [77, 18, 103, 105, 32, 61, 60], ⟨679, true, (105119/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 8,9, true⟩, [78, 19, 104, 106, 73, 97, 65], ⟨789, false, (379971/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [77, 11, 104, 105, 18, 57, 16], ⟨267, true, (40399/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [78, 12, 105, 106, 70, 45, 47], ⟨279, true, (209891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [78, 25, 106, 69, 124, 123, 56], ⟨27, true, (209079/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,5, false⟩, [78, 18, 107, 9, 48, 24, 105], ⟨457, true, (28989/200000)⟩⟩, ⟨.polynomial 70, [47, 84], ⟨239, true, (41943/200000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (41943/200000)⟩, ⟨457, true, (28989/200000)⟩, ⟨27, true, (209079/1000000)⟩, ⟨279, true, (209891/1000000)⟩, ⟨267, true, (40399/200000)⟩, ⟨789, false, (379971/1000000)⟩, ⟨679, true, (105119/500000)⟩, ⟨167, true, (5909/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [2, 119, 113], ⟨28, true, (395079/1000000)⟩⟩, ⟨.polynomial 71, [16, 66, 113], ⟨34, true, (476123/1000000)⟩⟩, ⟨.polynomial 72, [21, 124, 42], ⟨13, true, (388719/1000000)⟩⟩, ⟨.polynomial 73, [22, 123, 42], ⟨39, true, (83913/200000)⟩⟩, ⟨.polynomial 74, [73, 126, 42], ⟨14, true, (55967/125000)⟩⟩, ⟨.polynomial 2, [128, 127, 42], ⟨15, true, (186301/500000)⟩⟩, ⟨.polynomial 75, [128, 20, 13], ⟨17, true, (7739/20000)⟩⟩, ⟨.polynomial 76, [129, 77, 42], ⟨18, true, (423317/1000000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (423317/1000000)⟩, ⟨17, true, (7739/20000)⟩, ⟨15, true, (186301/500000)⟩, ⟨14, true, (55967/125000)⟩, ⟨39, true, (83913/200000)⟩, ⟨13, true, (388719/1000000)⟩, ⟨34, true, (476123/1000000)⟩, ⟨28, true, (395079/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨18, true, (423317/1000000)⟩, ⟨17, true, (7739/20000)⟩, ⟨15, true, (186301/500000)⟩, ⟨14, true, (55967/125000)⟩, ⟨39, true, (83913/200000)⟩, ⟨13, true, (388719/1000000)⟩, ⟨34, true, (476123/1000000)⟩, ⟨28, true, (395079/1000000)⟩, ⟨239, true, (41943/200000)⟩, ⟨457, true, (28989/200000)⟩, ⟨27, true, (209079/1000000)⟩, ⟨279, true, (209891/1000000)⟩, ⟨267, true, (40399/200000)⟩, ⟨789, false, (379971/1000000)⟩, ⟨679, true, (105119/500000)⟩, ⟨578, false, (13297/50000)⟩, ⟨157, false, (258647/500000)⟩, ⟨147, false, (63181/125000)⟩, ⟨127, true, (175841/500000)⟩, ⟨237, true, (51181/500000)⟩, ⟨67, true, (52431/500000)⟩, ⟨578, true, (120853/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨678, true, (26481/250000)⟩, ⟨157, true, (311453/1000000)⟩, ⟨789, true, (34519/250000)⟩, ⟨178, true, (39673/250000)⟩, ⟨147, true, (32011/125000)⟩, ⟨137, false, (8151/25000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨568, true, (280439/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨256, false, (565497/1000000)⟩, ⟨246, false, (589157/1000000)⟩, ⟨68, false, (2547/10000)⟩, ⟨135, false, (351647/500000)⟩, ⟨123, true, (286817/1000000)⟩, ⟨59, true, (77483/200000)⟩, ⟨49, true, (22279/50000)⟩, ⟨257, true, (151411/1000000)⟩, ⟨379, true, (108619/1000000)⟩, ⟨137, true, (105169/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 32, 35, 36, 37, 38, 39, 40, 41, 42, 44, 51, 52, 53, 54, 55, 56, 63, 64, 69, 71, 80, 83, 84, 85, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 77, [20, 86, 14], ⟨79, true, (4081/10000)⟩⟩, ⟨.polynomial 78, [20, 84, 80], ⟨234, true, (144181/500000)⟩⟩, ⟨.polynomial 79, [45, 82, 23], ⟨258, true, (22829/62500)⟩⟩, ⟨.polynomial 80, [21, 83, 30], ⟨128, true, (301687/500000)⟩⟩, ⟨.polynomial 81, [16, 84, 28], ⟨268, true, (400919/1000000)⟩⟩, ⟨.polynomial 82, [85, 16, 31], ⟨289, true, (440967/1000000)⟩⟩, ⟨.polynomial 83, [85, 83, 15], ⟨345, true, (66189/200000)⟩⟩, ⟨.polynomial 84, [86, 52, 35], ⟨134, true, (279713/500000)⟩⟩]
def state16 : List Endpoint := [⟨134, true, (279713/500000)⟩, ⟨345, true, (66189/200000)⟩, ⟨289, true, (440967/1000000)⟩, ⟨268, true, (400919/1000000)⟩, ⟨128, true, (301687/500000)⟩, ⟨258, true, (22829/62500)⟩, ⟨234, true, (144181/500000)⟩, ⟨79, true, (4081/10000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [85, 84, 29], ⟨358, true, (306853/1000000)⟩⟩, ⟨.polynomial 86, [54, 85, 36], ⟨138, true, (46203/100000)⟩⟩, ⟨.polynomial 87, [86, 54, 36], ⟨389, true, (67939/200000)⟩⟩, ⟨.polynomial 88, [101, 97, 15, 100, 70], ⟨36, true, (66879/500000)⟩⟩, ⟨.polynomial 10, [104, 94, 19, 96, 66], ⟨24, true, (350951/1000000)⟩⟩, ⟨.polynomial 11, [19, 90, 103, 92, 66], ⟨37, true, (198879/1000000)⟩⟩, ⟨.polynomial 12, [12, 92, 54, 7, 66], ⟨235, true, (141277/500000)⟩⟩, ⟨.polynomial 13, [13, 92, 0, 94, 68], ⟨237, true, (112889/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (112889/1000000)⟩, ⟨235, true, (141277/500000)⟩, ⟨37, true, (198879/1000000)⟩, ⟨24, true, (350951/1000000)⟩, ⟨36, true, (66879/500000)⟩, ⟨389, true, (67939/200000)⟩, ⟨138, true, (46203/100000)⟩, ⟨358, true, (306853/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [8, 93, 95, 94, 69], ⟨137, true, (215351/1000000)⟩⟩, ⟨.polynomial 16, [107, 90, 58, 10, 80], ⟨359, true, (33543/125000)⟩⟩, ⟨.polynomial 18, [9, 91, 0, 92, 71], ⟨589, true, (22747/200000)⟩⟩, ⟨.polynomial 19, [24, 100, 107, 59, 86], ⟨136, true, (35479/200000)⟩⟩, ⟨.polynomial 21, [23, 101, 108, 104, 87], ⟨146, true, (2093/8000)⟩⟩, ⟨.polynomial 89, [26, 90, 108, 99, 81], ⟨139, true, (129411/1000000)⟩⟩, ⟨.polynomial 23, [106, 90, 103, 94, 45], ⟨129, true, (116927/1000000)⟩⟩, ⟨.polynomial 90, [19, 92, 0, 93, 78], ⟨189, true, (102729/1000000)⟩⟩]
def state18 : List Endpoint := [⟨189, true, (102729/1000000)⟩, ⟨129, true, (116927/1000000)⟩, ⟨139, true, (129411/1000000)⟩, ⟨146, true, (2093/8000)⟩, ⟨136, true, (35479/200000)⟩, ⟨589, true, (22747/200000)⟩, ⟨359, true, (33543/125000)⟩, ⟨137, true, (215351/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 91, [105, 0, 20, 92, 72], ⟨129, true, (135059/1000000)⟩⟩, ⟨.polynomial 92, [17, 94, 3, 100, 64], ⟨149, true, (96701/1000000)⟩⟩, ⟨.polynomial 24, [104, 94, 6, 95, 48], ⟨139, true, (5707/40000)⟩⟩, ⟨.polynomial 93, [17, 96, 0, 97, 66], ⟨189, true, (5551/50000)⟩⟩, ⟨.polynomial 94, [119, 62, 117, 23, 64], ⟨68, true, (56027/500000)⟩⟩, ⟨.polynomial 94, [120, 63, 118, 24, 67], ⟨256, true, (248787/1000000)⟩⟩, ⟨.polynomial 25, [118, 25, 1, 111, 78], ⟨26, true, (49059/500000)⟩⟩, ⟨.polynomial 25, [119, 26, 2, 112, 78], ⟨168, true, (70927/250000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (70927/250000)⟩, ⟨26, true, (49059/500000)⟩, ⟨256, true, (248787/1000000)⟩, ⟨68, true, (56027/500000)⟩, ⟨189, true, (5551/50000)⟩, ⟨139, true, (5707/40000)⟩, ⟨149, true, (96701/1000000)⟩, ⟨129, true, (135059/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [33, 112, 117, 50, 78], ⟨178, true, (51843/250000)⟩⟩, ⟨.polynomial 95, [118, 44, 32, 113, 79], ⟨789, true, (86751/500000)⟩⟩, ⟨.polynomial 96, [117, 17, 52, 113, 65], ⟨147, true, (258207/1000000)⟩⟩, ⟨.polynomial 97, [19, 60, 53, 112, 64], ⟨257, true, (26019/125000)⟩⟩, ⟨.polynomial 98, [0, 3, 116, 61, 66], ⟨578, true, (37001/250000)⟩⟩, ⟨.polynomial 99, [116, 62, 114, 2, 66], ⟨457, true, (16249/100000)⟩⟩, ⟨.polynomial 100, [112, 5, 109, 108, 53], ⟨148, true, (158577/1000000)⟩⟩, ⟨.polynomial 30, [109, 8, 35, 128, 36, 127, 77], ⟨125, true, (89697/200000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (89697/200000)⟩, ⟨148, true, (158577/1000000)⟩, ⟨457, true, (16249/100000)⟩, ⟨578, true, (37001/250000)⟩, ⟨257, true, (26019/125000)⟩, ⟨147, true, (258207/1000000)⟩, ⟨789, true, (86751/500000)⟩, ⟨178, true, (51843/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 101, [37, 126, 21, 9, 34, 129, 78], ⟨259, true, (338197/1000000)⟩⟩, ⟨.polynomial 31, [34, 129, 116, 29, 33, 130, 80], ⟨46, true, (141227/1000000)⟩⟩, ⟨.polynomial 102, [112, 30, 32, 131, 33, 130, 81], ⟨68, true, (37119/250000)⟩⟩, ⟨.polynomial 103, [34, 129, 24, 31, 32, 132, 81], ⟨359, true, (147903/500000)⟩⟩, ⟨.polynomial 104, [128, 129, 5, 54, 126, 45, 98], ⟨47, true, (57227/250000)⟩⟩, ⟨.polynomial 105, [5, 131, 126, 86, 15, 132, 110], ⟨156, true, (103499/500000)⟩⟩, ⟨.polynomial 106, [116, 50, 36, 87, 37, 133, 85], ⟨89, true, (4419/10000)⟩⟩, ⟨.polynomial 33, [35, 22, 133, 87, 51, 128, 114], ⟨369, true, (47301/200000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (47301/200000)⟩, ⟨89, true, (4419/10000)⟩, ⟨156, true, (103499/500000)⟩, ⟨47, true, (57227/250000)⟩, ⟨359, true, (147903/500000)⟩, ⟨68, true, (37119/250000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨259, true, (338197/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨369, true, (47301/200000)⟩, ⟨89, true, (4419/10000)⟩, ⟨156, true, (103499/500000)⟩, ⟨47, true, (57227/250000)⟩, ⟨359, true, (147903/500000)⟩, ⟨68, true, (37119/250000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨259, true, (338197/1000000)⟩, ⟨125, true, (89697/200000)⟩, ⟨148, true, (158577/1000000)⟩, ⟨457, true, (16249/100000)⟩, ⟨578, true, (37001/250000)⟩, ⟨789, true, (86751/500000)⟩, ⟨178, true, (51843/250000)⟩, ⟨168, true, (70927/250000)⟩, ⟨26, true, (49059/500000)⟩, ⟨189, true, (5551/50000)⟩, ⟨139, true, (5707/40000)⟩, ⟨149, true, (96701/1000000)⟩, ⟨129, true, (135059/1000000)⟩, ⟨146, true, (2093/8000)⟩, ⟨136, true, (35479/200000)⟩, ⟨589, true, (22747/200000)⟩, ⟨137, true, (215351/1000000)⟩, ⟨237, true, (112889/1000000)⟩, ⟨235, true, (141277/500000)⟩, ⟨37, true, (198879/1000000)⟩, ⟨24, true, (350951/1000000)⟩, ⟨36, true, (66879/500000)⟩, ⟨345, true, (66189/200000)⟩, ⟨289, true, (440967/1000000)⟩, ⟨128, true, (301687/500000)⟩, ⟨234, true, (144181/500000)⟩, ⟨18, true, (423317/1000000)⟩, ⟨15, true, (186301/500000)⟩, ⟨14, true, (55967/125000)⟩, ⟨28, true, (395079/1000000)⟩, ⟨239, true, (41943/200000)⟩, ⟨27, true, (209079/1000000)⟩, ⟨789, false, (379971/1000000)⟩, ⟨578, false, (13297/50000)⟩, ⟨157, false, (258647/500000)⟩, ⟨147, false, (63181/125000)⟩, ⟨127, true, (175841/500000)⟩, ⟨157, true, (311453/1000000)⟩, ⟨137, false, (8151/25000)⟩, ⟨127, false, (9747/20000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨568, true, (280439/1000000)⟩, ⟨268, false, (267173/500000)⟩, ⟨256, false, (565497/1000000)⟩, ⟨246, false, (589157/1000000)⟩, ⟨123, true, (286817/1000000)⟩, ⟨59, true, (77483/200000)⟩, ⟨49, true, (22279/50000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 23, 27, 28, 29, 31, 32, 33, 34, 35, 36, 41, 42, 44, 46, 48, 50, 51, 55, 56, 58, 61, 63, 64, 65, 66, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [6, 19, 95, 93, 56, 90, 77], ⟨469, true, (314917/1000000)⟩⟩, ⟨.polynomial 35, [99, 20, 96, 9, 56, 91, 78], ⟨569, true, (63743/250000)⟩⟩, ⟨.polynomial 107, [7, 21, 3, 92, 97, 33, 79], ⟨689, true, (33111/100000)⟩⟩, ⟨.polynomial 108, [38, 92, 12, 41, 36, 95, 49], ⟨48, true, (58563/250000)⟩⟩, ⟨.polynomial 37, [93, 103, 98, 29, 40, 90, 66], ⟨27, true, (59681/250000)⟩⟩, ⟨.polynomial 109, [94, 9, 17, 30, 35, 91, 67], ⟨279, true, (249917/1000000)⟩⟩, ⟨.polynomial 110, [19, 35, 87, 93, 15, 92, 68], ⟨147, true, (141003/500000)⟩⟩, ⟨.polynomial 111, [91, 33, 41, 95, 42, 93, 52], ⟨45, true, (30933/100000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (30933/100000)⟩, ⟨147, true, (141003/500000)⟩, ⟨279, true, (249917/1000000)⟩, ⟨27, true, (59681/250000)⟩, ⟨48, true, (58563/250000)⟩, ⟨689, true, (33111/100000)⟩, ⟨569, true, (63743/250000)⟩, ⟨469, true, (314917/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 112, [42, 93, 88, 34, 41, 94, 53], ⟨58, true, (18857/50000)⟩⟩, ⟨.polynomial 113, [93, 33, 17, 97, 102, 95, 54], ⟨245, true, (8179/25000)⟩⟩, ⟨.polynomial 114, [110, 60, 41, 108, 46, 12, 78], ⟨256, true, (143519/500000)⟩⟩, ⟨.polynomial 45, [43, 55, 104, 97, 65, 21, 74], ⟨257, true, (106921/500000)⟩⟩, ⟨.polynomial 115, [7, 34, 101, 67, 106, 19, 88], ⟨579, true, (182953/1000000)⟩⟩, ⟨.polynomial 116, [71, 19, 66], ⟨24, false, (616083/1000000)⟩⟩, ⟨.polynomial 117, [72, 112, 66], ⟨25, false, (12813/20000)⟩⟩, ⟨.polynomial 118, [30, 112, 105], ⟨12, true, (142059/500000)⟩⟩]
def state23 : List Endpoint := [⟨12, true, (142059/500000)⟩, ⟨25, false, (12813/20000)⟩, ⟨24, false, (616083/1000000)⟩, ⟨579, true, (182953/1000000)⟩, ⟨257, true, (106921/500000)⟩, ⟨256, true, (143519/500000)⟩, ⟨245, true, (8179/25000)⟩, ⟨58, true, (18857/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [11, 110, 105], ⟨28, true, (106181/250000)⟩⟩, ⟨.polynomial 50, [43, 20, 105], ⟨34, true, (520787/1000000)⟩⟩, ⟨.polynomial 119, [46, 115, 39], ⟨13, true, (404153/1000000)⟩⟩, ⟨.polynomial 52, [47, 114, 19], ⟨39, true, (463263/1000000)⟩⟩, ⟨.polynomial 53, [26, 117, 40], ⟨14, true, (123963/250000)⟩⟩, ⟨.polynomial 54, [27, 116, 20], ⟨49, true, (68643/125000)⟩⟩, ⟨.polynomial 55, [120, 119, 24], ⟨15, true, (196499/500000)⟩⟩, ⟨.polynomial 56, [121, 118, 21], ⟨59, true, (110243/250000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (110243/250000)⟩, ⟨15, true, (196499/500000)⟩, ⟨49, true, (68643/125000)⟩, ⟨14, true, (123963/250000)⟩, ⟨39, true, (463263/1000000)⟩, ⟨13, true, (404153/1000000)⟩, ⟨34, true, (520787/1000000)⟩, ⟨28, true, (106181/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [121, 29, 38], ⟨18, true, (8206/15625)⟩⟩, ⟨.polynomial 58, [30, 120, 22], ⟨89, true, (286293/500000)⟩⟩, ⟨.polynomial 59, [50, 118, 114], ⟨234, true, (298889/1000000)⟩⟩, ⟨.polynomial 120, [74, 73, 50], ⟨123, false, (47623/100000)⟩⟩, ⟨.polynomial 121, [16, 74, 69], ⟨125, false, (395401/500000)⟩⟩, ⟨.polynomial 60, [17, 118, 40], ⟨258, true, (227423/500000)⟩⟩, ⟨.polynomial 61, [73, 119, 43], ⟨128, true, (326027/500000)⟩⟩, ⟨.polynomial 62, [120, 25, 43], ⟨289, true, (516419/1000000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (516419/1000000)⟩, ⟨128, true, (326027/500000)⟩, ⟨258, true, (227423/500000)⟩, ⟨125, false, (395401/500000)⟩, ⟨123, false, (47623/100000)⟩, ⟨234, true, (298889/1000000)⟩, ⟨89, true, (286293/500000)⟩, ⟨18, true, (8206/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨289, true, (516419/1000000)⟩, ⟨128, true, (326027/500000)⟩, ⟨258, true, (227423/500000)⟩, ⟨125, false, (395401/500000)⟩, ⟨123, false, (47623/100000)⟩, ⟨234, true, (298889/1000000)⟩, ⟨89, true, (286293/500000)⟩, ⟨18, true, (8206/15625)⟩, ⟨59, true, (110243/250000)⟩, ⟨15, true, (196499/500000)⟩, ⟨49, true, (68643/125000)⟩, ⟨14, true, (123963/250000)⟩, ⟨39, true, (463263/1000000)⟩, ⟨13, true, (404153/1000000)⟩, ⟨34, true, (520787/1000000)⟩, ⟨28, true, (106181/250000)⟩, ⟨12, true, (142059/500000)⟩, ⟨25, false, (12813/20000)⟩, ⟨24, false, (616083/1000000)⟩, ⟨579, true, (182953/1000000)⟩, ⟨257, true, (106921/500000)⟩, ⟨256, true, (143519/500000)⟩, ⟨245, true, (8179/25000)⟩, ⟨58, true, (18857/50000)⟩, ⟨45, true, (30933/100000)⟩, ⟨147, true, (141003/500000)⟩, ⟨27, true, (59681/250000)⟩, ⟨48, true, (58563/250000)⟩, ⟨569, true, (63743/250000)⟩, ⟨68, true, (37119/250000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨259, true, (338197/1000000)⟩, ⟨125, true, (89697/200000)⟩, ⟨148, true, (158577/1000000)⟩, ⟨457, true, (16249/100000)⟩, ⟨26, true, (49059/500000)⟩, ⟨189, true, (5551/50000)⟩, ⟨139, true, (5707/40000)⟩, ⟨149, true, (96701/1000000)⟩, ⟨129, true, (135059/1000000)⟩, ⟨137, true, (215351/1000000)⟩, ⟨237, true, (112889/1000000)⟩, ⟨235, true, (141277/500000)⟩, ⟨37, true, (198879/1000000)⟩, ⟨24, true, (350951/1000000)⟩, ⟨239, true, (41943/200000)⟩, ⟨789, false, (379971/1000000)⟩, ⟨578, false, (13297/50000)⟩, ⟨147, false, (63181/125000)⟩, ⟨127, true, (175841/500000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (274277944917/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 37, 38, 39, 40, 41, 42, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 69, 71, 72, 74, 75, 79, 80, 81, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [84, 82, 34], ⟨345, true, (34849/100000)⟩⟩, ⟨.polynomial 122, [85, 41, 26], ⟨134, true, (590357/1000000)⟩⟩, ⟨.polynomial 123, [21, 48], ⟨589, true, (114999/1000000)⟩⟩, ⟨.polynomial 65, [8], ⟨123, true, (298889/1000000)⟩⟩, ⟨.polynomial 65, [8], ⟨234, false, (47623/100000)⟩⟩, ⟨.polynomial 124, [3], ⟨145, false, (409643/1000000)⟩⟩, ⟨.polynomial 67, [5], ⟨135, false, (65151/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,8, true⟩, [81, 93, 100, 42, 22, 72], ⟨68, false, (245989/1000000)⟩⟩]
def state26 : List Endpoint := [⟨68, false, (245989/1000000)⟩, ⟨135, false, (65151/100000)⟩, ⟨145, false, (409643/1000000)⟩, ⟨234, false, (47623/100000)⟩, ⟨123, true, (298889/1000000)⟩, ⟨589, true, (114999/1000000)⟩, ⟨134, true, (590357/1000000)⟩, ⟨345, true, (34849/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, true⟩, [82, 94, 101, 43, 26, 71], ⟨246, false, (72243/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,5, true⟩, [83, 95, 102, 44, 26, 12], ⟨256, false, (543709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [84, 96, 103, 45, 23, 6], ⟨136, true, (92309/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [85, 97, 104, 46, 23, 56, 48], ⟨369, true, (48893/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [86, 98, 105, 47, 23, 101], ⟨146, true, (13713/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [87, 99, 106, 48, 40, 100, 46], ⟨468, true, (26259/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [88, 100, 107, 49, 23, 46], ⟨156, true, (55243/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [89, 101, 108, 50, 38, 17, 92], ⟨568, true, (335323/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (335323/1000000)⟩, ⟨156, true, (55243/250000)⟩, ⟨468, true, (26259/125000)⟩, ⟨146, true, (13713/50000)⟩, ⟨369, true, (48893/200000)⟩, ⟨136, true, (92309/500000)⟩, ⟨256, false, (543709/1000000)⟩, ⟨246, false, (72243/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [90, 102, 109, 51, 23, 17], ⟨168, true, (309141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [91, 103, 110, 52, 23, 17, 53], ⟨689, true, (84671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [91, 103, 108, 44, 34, 80], ⟨127, false, (48643/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 3,1, false⟩, [92, 104, 109, 45, 32, 15, 77], ⟨137, false, (157739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 3,9, false⟩, [93, 105, 110, 46, 32, 65, 77], ⟨379, false, (320883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [94, 106, 111, 47, 45, 43, 100], ⟨457, true, (43499/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [95, 107, 112, 48, 33, 111, 55], ⟨147, true, (144667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [96, 108, 113, 49, 46, 25], ⟨578, true, (149587/1000000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (149587/1000000)⟩, ⟨147, true, (144667/500000)⟩, ⟨457, true, (43499/250000)⟩, ⟨379, false, (320883/1000000)⟩, ⟨137, false, (157739/500000)⟩, ⟨127, false, (48643/100000)⟩, ⟨689, true, (84671/250000)⟩, ⟨168, true, (309141/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [97, 109, 114, 50, 31, 25], ⟨178, true, (105831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [96, 106, 115, 68, 34, 108, 102], ⟨157, true, (317331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [95, 13, 119, 56, 40, 39], ⟨36, true, (70061/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [96, 14, 120, 57, 123, 32, 23], ⟨236, true, (39261/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [95, 13, 121, 122, 72, 50, 117], ⟨246, true, (183161/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [96, 14, 122, 123, 55, 49, 78], ⟨267, true, (48319/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [97, 15, 123, 124, 45, 32, 31], ⟨268, true, (461001/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [98, 16, 124, 125, 121, 7, 6], ⟨678, true, (58847/500000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (58847/500000)⟩, ⟨268, true, (461001/1000000)⟩, ⟨267, true, (48319/200000)⟩, ⟨246, true, (183161/500000)⟩, ⟨236, true, (39261/250000)⟩, ⟨36, true, (70061/500000)⟩, ⟨157, true, (317331/1000000)⟩, ⟨178, true, (105831/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [98, 60, 123, 126, 101, 112, 70], ⟨146, false, (2039/4000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [99, 61, 124, 127, 97, 30], ⟨689, false, (306637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,2, false⟩, [99, 17, 63, 127, 50, 49], ⟨26, true, (108479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [30, 119, 123, 76, 0, 8, 65], ⟨67, true, (122421/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [89, 4, 121, 6, 123, 22], ⟨478, true, (98013/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [90, 5, 122, 7, 39, 21], ⟨578, true, (9909/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, false⟩, [99, 16, 120, 122, 43, 80], ⟨237, true, (114971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [100, 17, 121, 123, 37, 122], ⟨137, true, (221467/1000000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (221467/1000000)⟩, ⟨237, true, (114971/1000000)⟩, ⟨578, true, (9909/62500)⟩, ⟨478, true, (98013/1000000)⟩, ⟨67, true, (122421/1000000)⟩, ⟨26, true, (108479/1000000)⟩, ⟨689, false, (306637/500000)⟩, ⟨146, false, (2039/4000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨137, true, (221467/1000000)⟩, ⟨237, true, (114971/1000000)⟩, ⟨578, true, (9909/62500)⟩, ⟨478, true, (98013/1000000)⟩, ⟨67, true, (122421/1000000)⟩, ⟨26, true, (108479/1000000)⟩, ⟨689, false, (306637/500000)⟩, ⟨146, false, (2039/4000)⟩, ⟨678, true, (58847/500000)⟩, ⟨268, true, (461001/1000000)⟩, ⟨246, true, (183161/500000)⟩, ⟨236, true, (39261/250000)⟩, ⟨36, true, (70061/500000)⟩, ⟨157, true, (317331/1000000)⟩, ⟨178, true, (105831/500000)⟩, ⟨147, true, (144667/500000)⟩, ⟨457, true, (43499/250000)⟩, ⟨379, false, (320883/1000000)⟩, ⟨137, false, (157739/500000)⟩, ⟨127, false, (48643/100000)⟩, ⟨689, true, (84671/250000)⟩, ⟨168, true, (309141/1000000)⟩, ⟨568, true, (335323/1000000)⟩, ⟨156, true, (55243/250000)⟩, ⟨468, true, (26259/125000)⟩, ⟨146, true, (13713/50000)⟩, ⟨369, true, (48893/200000)⟩, ⟨136, true, (92309/500000)⟩, ⟨256, false, (543709/1000000)⟩, ⟨246, false, (72243/125000)⟩, ⟨68, false, (245989/1000000)⟩, ⟨135, false, (65151/100000)⟩, ⟨145, false, (409643/1000000)⟩, ⟨123, true, (298889/1000000)⟩, ⟨345, true, (34849/100000)⟩, ⟨289, true, (516419/1000000)⟩, ⟨128, true, (326027/500000)⟩, ⟨125, false, (395401/500000)⟩, ⟨59, true, (110243/250000)⟩, ⟨49, true, (68643/125000)⟩, ⟨28, true, (106181/250000)⟩, ⟨24, false, (616083/1000000)⟩, ⟨257, true, (106921/500000)⟩, ⟨256, true, (143519/500000)⟩, ⟨27, true, (59681/250000)⟩, ⟨569, true, (63743/250000)⟩, ⟨68, true, (37119/250000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨259, true, (338197/1000000)⟩, ⟨125, true, (89697/200000)⟩, ⟨148, true, (158577/1000000)⟩, ⟨139, true, (5707/40000)⟩, ⟨129, true, (135059/1000000)⟩, ⟨239, true, (41943/200000)⟩, ⟨578, false, (13297/50000)⟩, ⟨147, false, (63181/125000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 40, 41, 43, 48, 50, 55, 58, 60, 61, 66, 68, 69, 70, 71, 72, 73, 77, 79, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 130, 131, 132, 133, 134, 135] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, true⟩, [66, 16, 85, 87, 31, 32], ⟨157, false, (23743/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,8, false⟩, [67, 17, 86, 88, 64, 51, 81], ⟨178, false, (337111/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [66, 4, 86, 87, 35, 51, 38], ⟨127, true, (398301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [67, 5, 87, 88, 14, 46, 12], ⟨267, true, (4857/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [68, 6, 88, 89, 57, 52, 39], ⟨279, true, (147883/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,6, false⟩, [69, 7, 89, 90, 32, 28, 26], ⟨167, true, (54107/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [70, 8, 90, 91, 32, 51, 26], ⟨679, true, (66293/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,5, false⟩, [70, 21, 91, 7, 41, 90, 89], ⟨457, true, (43871/250000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (43871/250000)⟩, ⟨679, true, (66293/250000)⟩, ⟨167, true, (54107/250000)⟩, ⟨279, true, (147883/500000)⟩, ⟨267, true, (4857/20000)⟩, ⟨127, true, (398301/1000000)⟩, ⟨178, false, (337111/1000000)⟩, ⟨157, false, (23743/50000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [13, 102, 97], ⟨12, true, (294479/1000000)⟩⟩, ⟨.polynomial 72, [21, 103, 36], ⟨13, true, (20887/50000)⟩⟩, ⟨.polynomial 73, [22, 102, 36], ⟨39, true, (477587/1000000)⟩⟩, ⟨.polynomial 74, [58, 105, 36], ⟨14, true, (508487/1000000)⟩⟩, ⟨.polynomial 2, [107, 106, 35], ⟨15, true, (101743/250000)⟩⟩, ⟨.polynomial 75, [107, 17, 7], ⟨17, true, (431849/1000000)⟩⟩, ⟨.polynomial 76, [108, 60, 35], ⟨18, true, (550617/1000000)⟩⟩, ⟨.polynomial 77, [19, 107, 8], ⟨79, true, (480593/1000000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (480593/1000000)⟩, ⟨18, true, (550617/1000000)⟩, ⟨17, true, (431849/1000000)⟩, ⟨15, true, (101743/250000)⟩, ⟨14, true, (508487/1000000)⟩, ⟨39, true, (477587/1000000)⟩, ⟨13, true, (20887/50000)⟩, ⟨12, true, (294479/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 125, [62, 108, 36], ⟨89, true, (1813/3125)⟩⟩, ⟨.polynomial 78, [18, 107, 104], ⟨234, true, (300971/1000000)⟩⟩, ⟨.polynomial 126, [108, 106, 21], ⟨248, true, (284013/1000000)⟩⟩, ⟨.polynomial 79, [61, 107, 21], ⟨258, true, (232693/500000)⟩⟩, ⟨.polynomial 80, [17, 108, 34], ⟨128, true, (702963/1000000)⟩⟩, ⟨.polynomial 83, [108, 106, 13], ⟨345, true, (90371/250000)⟩⟩, ⟨.polynomial 84, [109, 22, 37], ⟨134, true, (603801/1000000)⟩⟩, ⟨.polynomial 85, [108, 107, 25], ⟨358, true, (10767/31250)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (10767/31250)⟩, ⟨134, true, (603801/1000000)⟩, ⟨345, true, (90371/250000)⟩, ⟨128, true, (702963/1000000)⟩, ⟨258, true, (232693/500000)⟩, ⟨248, true, (284013/1000000)⟩, ⟨234, true, (300971/1000000)⟩, ⟨89, true, (1813/3125)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [24, 108, 38], ⟨138, true, (526129/1000000)⟩⟩, ⟨.polynomial 6, [16, 71, 65, 119, 95], ⟨26, true, (55261/500000)⟩⟩, ⟨.polynomial 127, [17, 6, 66, 75, 93], ⟨25, true, (195113/500000)⟩⟩, ⟨.polynomial 12, [9, 113, 60, 5, 92], ⟨235, true, (152573/500000)⟩⟩, ⟨.polynomial 13, [10, 113, 0, 115, 94], ⟨237, true, (119849/1000000)⟩⟩, ⟨.polynomial 14, [6, 114, 116, 115, 95], ⟨137, true, (1793/8000)⟩⟩, ⟨.polynomial 128, [126, 113, 17, 8, 61], ⟨45, true, (326213/1000000)⟩⟩, ⟨.polynomial 16, [127, 112, 69, 9, 104], ⟨359, true, (157753/500000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (157753/500000)⟩, ⟨45, true, (326213/1000000)⟩, ⟨137, true, (1793/8000)⟩, ⟨237, true, (119849/1000000)⟩, ⟨235, true, (152573/500000)⟩, ⟨25, true, (195113/500000)⟩, ⟨26, true, (55261/500000)⟩, ⟨138, true, (526129/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨359, true, (157753/500000)⟩, ⟨45, true, (326213/1000000)⟩, ⟨137, true, (1793/8000)⟩, ⟨237, true, (119849/1000000)⟩, ⟨235, true, (152573/500000)⟩, ⟨25, true, (195113/500000)⟩, ⟨26, true, (55261/500000)⟩, ⟨138, true, (526129/1000000)⟩, ⟨358, true, (10767/31250)⟩, ⟨134, true, (603801/1000000)⟩, ⟨345, true, (90371/250000)⟩, ⟨128, true, (702963/1000000)⟩, ⟨258, true, (232693/500000)⟩, ⟨248, true, (284013/1000000)⟩, ⟨234, true, (300971/1000000)⟩, ⟨89, true, (1813/3125)⟩, ⟨79, true, (480593/1000000)⟩, ⟨18, true, (550617/1000000)⟩, ⟨17, true, (431849/1000000)⟩, ⟨15, true, (101743/250000)⟩, ⟨14, true, (508487/1000000)⟩, ⟨39, true, (477587/1000000)⟩, ⟨13, true, (20887/50000)⟩, ⟨12, true, (294479/1000000)⟩, ⟨279, true, (147883/500000)⟩, ⟨267, true, (4857/20000)⟩, ⟨127, true, (398301/1000000)⟩, ⟨178, false, (337111/1000000)⟩, ⟨157, false, (23743/50000)⟩, ⟨689, false, (306637/500000)⟩, ⟨146, false, (2039/4000)⟩, ⟨678, true, (58847/500000)⟩, ⟨268, true, (461001/1000000)⟩, ⟨246, true, (183161/500000)⟩, ⟨157, true, (317331/1000000)⟩, ⟨147, true, (144667/500000)⟩, ⟨379, false, (320883/1000000)⟩, ⟨137, false, (157739/500000)⟩, ⟨127, false, (48643/100000)⟩, ⟨568, true, (335323/1000000)⟩, ⟨468, true, (26259/125000)⟩, ⟨256, false, (543709/1000000)⟩, ⟨246, false, (72243/125000)⟩, ⟨68, false, (245989/1000000)⟩, ⟨135, false, (65151/100000)⟩, ⟨123, true, (298889/1000000)⟩, ⟨125, false, (395401/500000)⟩, ⟨59, true, (110243/250000)⟩, ⟨49, true, (68643/125000)⟩, ⟨28, true, (106181/250000)⟩, ⟨24, false, (616083/1000000)⟩, ⟨27, true, (59681/250000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨148, true, (158577/1000000)⟩, ⟨139, true, (5707/40000)⟩, ⟨129, true, (135059/1000000)⟩, ⟨578, false, (13297/50000)⟩, ⟨147, false, (63181/125000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨168, false, (84237837781/173252750000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (70528599/125500000)⟩, ⟨29, false, (60915708041/125000000000)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 38, 39, 40, 41, 42, 45, 47, 49, 50, 51, 54, 56, 60, 61, 62, 63, 65, 69, 70, 71, 72, 73, 76, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 18, [8, 81, 0, 82, 67], ⟨589, true, (65257/500000)⟩⟩, ⟨.polynomial 19, [23, 89, 94, 46, 78], ⟨136, true, (94093/500000)⟩⟩, ⟨.polynomial 90, [13, 81, 57, 82, 48], ⟨189, true, (124699/1000000)⟩⟩, ⟨.polynomial 91, [91, 0, 14, 81, 67], ⟨129, true, (15831/100000)⟩⟩, ⟨.polynomial 92, [13, 83, 58, 87, 48], ⟨149, true, (28309/250000)⟩⟩, ⟨.polynomial 129, [14, 83, 3, 0, 35], ⟨139, true, (75981/500000)⟩⟩, ⟨.polynomial 93, [13, 85, 0, 86, 50], ⟨189, true, (66251/500000)⟩⟩, ⟨.polynomial 130, [13, 47, 59, 39, 49], ⟨68, true, (152823/1000000)⟩⟩]
def state35 : List Endpoint := [⟨68, true, (152823/1000000)⟩, ⟨189, true, (66251/500000)⟩, ⟨139, true, (75981/500000)⟩, ⟨149, true, (28309/250000)⟩, ⟨129, true, (15831/100000)⟩, ⟨189, true, (124699/1000000)⟩, ⟨136, true, (94093/500000)⟩, ⟨589, true, (65257/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 25, [101, 40, 0, 96, 72], ⟨26, true, (3669/31250)⟩⟩, ⟨.polynomial 25, [102, 41, 1, 97, 72], ⟨168, true, (169743/500000)⟩⟩, ⟨.polynomial 131, [104, 0, 103, 49, 53], ⟨156, true, (127561/500000)⟩⟩, ⟨.polynomial 28, [29, 98, 101, 37, 73], ⟨178, true, (116533/500000)⟩⟩, ⟨.polynomial 95, [102, 36, 28, 99, 74], ⟨789, true, (54491/250000)⟩⟩, ⟨.polynomial 97, [16, 47, 39, 97, 50], ⟨257, true, (14873/62500)⟩⟩, ⟨.polynomial 132, [17, 2, 101, 16, 52], ⟨378, true, (50137/500000)⟩⟩, ⟨.polynomial 133, [104, 3, 102, 50, 53], ⟨478, true, (99877/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (99877/1000000)⟩, ⟨378, true, (50137/500000)⟩, ⟨257, true, (14873/62500)⟩, ⟨789, true, (54491/250000)⟩, ⟨178, true, (116533/500000)⟩, ⟨156, true, (127561/500000)⟩, ⟨168, true, (169743/500000)⟩, ⟨26, true, (3669/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 98, [2, 4, 103, 50, 54], ⟨578, true, (174689/1000000)⟩⟩, ⟨.polynomial 29, [66, 70, 34, 30, 85], ⟨48, true, (133281/500000)⟩⟩, ⟨.polynomial 100, [100, 6, 2, 98, 74], ⟨148, true, (86963/500000)⟩⟩, ⟨.polynomial 134, [101, 6, 3, 18, 75], ⟨489, true, (62619/500000)⟩⟩, ⟨.polynomial 135, [1, 25, 31, 21, 33, 39, 89], ⟨58, true, (235467/500000)⟩⟩, ⟨.polynomial 136, [35, 114, 30, 12, 66, 73, 90], ⟨36, true, (160973/1000000)⟩⟩, ⟨.polynomial 137, [3, 13, 33, 74, 35, 115, 65], ⟨124, true, (593973/1000000)⟩⟩, ⟨.polynomial 30, [103, 14, 34, 117, 35, 116, 66], ⟨125, true, (559169/1000000)⟩⟩]
def state37 : List Endpoint := [⟨125, true, (559169/1000000)⟩, ⟨124, true, (593973/1000000)⟩, ⟨36, true, (160973/1000000)⟩, ⟨58, true, (235467/500000)⟩, ⟨489, true, (62619/500000)⟩, ⟨148, true, (86963/500000)⟩, ⟨48, true, (133281/500000)⟩, ⟨578, true, (174689/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [34, 117, 107, 2, 33, 118, 68], ⟨46, true, (33661/200000)⟩⟩, ⟨.polynomial 102, [105, 3, 32, 119, 33, 118, 69], ⟨68, true, (2892/15625)⟩⟩, ⟨.polynomial 104, [3, 116, 7, 77, 39, 44, 94], ⟨47, true, (261411/1000000)⟩⟩, ⟨.polynomial 138, [3, 1, 16, 76, 115, 6, 98], ⟨256, true, (42439/125000)⟩⟩, ⟨.polynomial 139, [116, 43, 106, 77, 24, 2, 99], ⟨269, true, (10189/62500)⟩⟩, ⟨.polynomial 32, [39, 119, 113, 11, 115, 8, 103], ⟨457, true, (36373/200000)⟩⟩, ⟨.polynomial 140, [7, 121, 118, 78, 63, 122, 105], ⟨146, true, (288057/1000000)⟩⟩, ⟨.polynomial 105, [7, 122, 119, 78, 3, 123, 106], ⟨156, true, (51131/200000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (51131/200000)⟩, ⟨146, true, (288057/1000000)⟩, ⟨457, true, (36373/200000)⟩, ⟨269, true, (10189/62500)⟩, ⟨256, true, (42439/125000)⟩, ⟨47, true, (261411/1000000)⟩, ⟨68, true, (2892/15625)⟩, ⟨46, true, (33661/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨156, true, (51131/200000)⟩, ⟨146, true, (288057/1000000)⟩, ⟨457, true, (36373/200000)⟩, ⟨269, true, (10189/62500)⟩, ⟨47, true, (261411/1000000)⟩, ⟨68, true, (2892/15625)⟩, ⟨46, true, (33661/200000)⟩, ⟨125, true, (559169/1000000)⟩, ⟨124, true, (593973/1000000)⟩, ⟨36, true, (160973/1000000)⟩, ⟨58, true, (235467/500000)⟩, ⟨489, true, (62619/500000)⟩, ⟨148, true, (86963/500000)⟩, ⟨578, true, (174689/1000000)⟩, ⟨478, true, (99877/1000000)⟩, ⟨378, true, (50137/500000)⟩, ⟨257, true, (14873/62500)⟩, ⟨178, true, (116533/500000)⟩, ⟨168, true, (169743/500000)⟩, ⟨26, true, (3669/31250)⟩, ⟨189, true, (66251/500000)⟩, ⟨149, true, (28309/250000)⟩, ⟨129, true, (15831/100000)⟩, ⟨136, true, (94093/500000)⟩, ⟨137, true, (1793/8000)⟩, ⟨237, true, (119849/1000000)⟩, ⟨235, true, (152573/500000)⟩, ⟨134, true, (603801/1000000)⟩, ⟨345, true, (90371/250000)⟩, ⟨128, true, (702963/1000000)⟩, ⟨18, true, (550617/1000000)⟩, ⟨15, true, (101743/250000)⟩, ⟨14, true, (508487/1000000)⟩, ⟨39, true, (477587/1000000)⟩, ⟨12, true, (294479/1000000)⟩, ⟨267, true, (4857/20000)⟩, ⟨127, true, (398301/1000000)⟩, ⟨178, false, (337111/1000000)⟩, ⟨157, false, (23743/50000)⟩, ⟨689, false, (306637/500000)⟩, ⟨678, true, (58847/500000)⟩, ⟨268, true, (461001/1000000)⟩, ⟨157, true, (317331/1000000)⟩, ⟨379, false, (320883/1000000)⟩, ⟨137, false, (157739/500000)⟩, ⟨127, false, (48643/100000)⟩, ⟨256, false, (543709/1000000)⟩, ⟨246, false, (72243/125000)⟩, ⟨135, false, (65151/100000)⟩, ⟨123, true, (298889/1000000)⟩, ⟨59, true, (110243/250000)⟩, ⟨28, true, (106181/250000)⟩, ⟨24, false, (616083/1000000)⟩, ⟨27, true, (59681/250000)⟩, ⟨578, false, (13297/50000)⟩, ⟨147, false, (63181/125000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 25, 27, 28, 30, 34, 35, 36, 41, 42, 43, 49, 51, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64, 66, 68, 69, 70, 73, 74, 76, 77, 79, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 141, [28, 87, 78, 33, 27, 50, 48], ⟨49, true, (17213/31250)⟩⟩, ⟨.polynomial 33, [10, 23, 87, 50, 34, 84, 73], ⟨369, true, (137929/500000)⟩⟩, ⟨.polynomial 34, [8, 24, 88, 10, 1, 85, 74], ⟨469, true, (187927/500000)⟩⟩, ⟨.polynomial 35, [92, 25, 89, 10, 53, 86, 75], ⟨569, true, (19013/62500)⟩⟩, ⟨.polynomial 142, [83, 33, 17, 53, 19, 11, 49], ⟨358, true, (71401/200000)⟩⟩, ⟨.polynomial 108, [37, 87, 17, 58, 35, 89, 50], ⟨48, true, (143923/500000)⟩⟩, ⟨.polynomial 143, [6, 88, 24, 22, 81, 41, 51], ⟨568, true, (16891/50000)⟩⟩, ⟨.polynomial 144, [41, 2, 37, 33, 58, 87, 72], ⟨35, true, (118693/200000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (118693/200000)⟩, ⟨568, true, (16891/50000)⟩, ⟨48, true, (143923/500000)⟩, ⟨358, true, (71401/200000)⟩, ⟨569, true, (19013/62500)⟩, ⟨469, true, (187927/500000)⟩, ⟨369, true, (137929/500000)⟩, ⟨49, true, (17213/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [90, 0, 93, 34, 59, 87, 71], ⟨27, true, (65417/250000)⟩⟩, ⟨.polynomial 110, [26, 37, 23, 89, 21, 88, 72], ⟨147, true, (162999/500000)⟩⟩, ⟨.polynomial 145, [44, 25, 40, 35, 61, 34, 75], ⟨37, true, (227217/1000000)⟩⟩, ⟨.polynomial 111, [89, 0, 42, 92, 43, 90, 55], ⟨45, true, (358821/1000000)⟩⟩, ⟨.polynomial 113, [90, 37, 19, 93, 20, 91, 56], ⟨245, true, (77371/200000)⟩⟩, ⟨.polynomial 146, [20, 28, 88, 38, 42, 92, 57], ⟨258, true, (478447/1000000)⟩⟩, ⟨.polynomial 147, [97, 29, 32, 39, 55, 38, 79], ⟨367, true, (91343/500000)⟩⟩, ⟨.polynomial 148, [89, 96, 36, 94, 91, 39, 58], ⟨145, true, (124729/1000000)⟩⟩]
def state40 : List Endpoint := [⟨145, true, (124729/1000000)⟩, ⟨367, true, (91343/500000)⟩, ⟨258, true, (478447/1000000)⟩, ⟨245, true, (77371/200000)⟩, ⟨45, true, (358821/1000000)⟩, ⟨37, true, (227217/1000000)⟩, ⟨147, true, (162999/500000)⟩, ⟨27, true, (65417/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [12, 97, 13, 95, 92, 1, 59], ⟨456, true, (125023/500000)⟩⟩, ⟨.polynomial 149, [97, 101, 24, 98, 66, 19, 72], ⟨235, true, (76971/250000)⟩⟩, ⟨.polynomial 114, [52, 11, 47, 107, 69, 18, 86], ⟨256, true, (181569/500000)⟩⟩, ⟨.polynomial 150, [53, 32, 49, 35, 70, 61, 84], ⟨57, true, (377979/1000000)⟩⟩, ⟨.polynomial 151, [2, 37, 99, 49, 45, 95, 82], ⟨257, true, (241487/1000000)⟩⟩, ⟨.polynomial 152, [7, 107, 31, 24, 72, 17, 60], ⟨25, true, (20421/50000)⟩⟩, ⟨.polynomial 153, [50, 95, 6, 20, 49, 18, 70], ⟨469, true, (386343/1000000)⟩⟩, ⟨.polynomial 154, [10, 108, 11, 105, 1, 37, 75], ⟨578, true, (89387/500000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (89387/500000)⟩, ⟨469, true, (386343/1000000)⟩, ⟨25, true, (20421/50000)⟩, ⟨257, true, (241487/1000000)⟩, ⟨57, true, (377979/1000000)⟩, ⟨256, true, (181569/500000)⟩, ⟨235, true, (76971/250000)⟩, ⟨456, true, (125023/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨578, true, (89387/500000)⟩, ⟨469, true, (386343/1000000)⟩, ⟨257, true, (241487/1000000)⟩, ⟨57, true, (377979/1000000)⟩, ⟨256, true, (181569/500000)⟩, ⟨235, true, (76971/250000)⟩, ⟨456, true, (125023/500000)⟩, ⟨245, true, (77371/200000)⟩, ⟨45, true, (358821/1000000)⟩, ⟨37, true, (227217/1000000)⟩, ⟨147, true, (162999/500000)⟩, ⟨27, true, (65417/250000)⟩, ⟨35, true, (118693/200000)⟩, ⟨48, true, (143923/500000)⟩, ⟨369, true, (137929/500000)⟩, ⟨156, true, (51131/200000)⟩, ⟨146, true, (288057/1000000)⟩, ⟨457, true, (36373/200000)⟩, ⟨47, true, (261411/1000000)⟩, ⟨68, true, (2892/15625)⟩, ⟨46, true, (33661/200000)⟩, ⟨125, true, (559169/1000000)⟩, ⟨124, true, (593973/1000000)⟩, ⟨36, true, (160973/1000000)⟩, ⟨58, true, (235467/500000)⟩, ⟨489, true, (62619/500000)⟩, ⟨148, true, (86963/500000)⟩, ⟨478, true, (99877/1000000)⟩, ⟨378, true, (50137/500000)⟩, ⟨178, true, (116533/500000)⟩, ⟨168, true, (169743/500000)⟩, ⟨26, true, (3669/31250)⟩, ⟨189, true, (66251/500000)⟩, ⟨136, true, (94093/500000)⟩, ⟨137, true, (1793/8000)⟩, ⟨237, true, (119849/1000000)⟩, ⟨15, true, (101743/250000)⟩, ⟨12, true, (294479/1000000)⟩, ⟨127, true, (398301/1000000)⟩, ⟨178, false, (337111/1000000)⟩, ⟨157, false, (23743/50000)⟩, ⟨678, true, (58847/500000)⟩, ⟨127, false, (48643/100000)⟩, ⟨256, false, (543709/1000000)⟩, ⟨246, false, (72243/125000)⟩, ⟨578, false, (13297/50000)⟩, ⟨237, false, (204231/1000000)⟩, ⟨17, false, (109179/200000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 47, 48, 49, 55, 58, 60, 61, 62, 64, 69, 70, 71, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 155, [21, 72, 36, 69, 37, 0, 39], ⟨25, true, (211349/500000)⟩⟩, ⟨.polynomial 156, [8, 42, 7, 70, 5, 28, 45], ⟨578, true, (181771/1000000)⟩⟩, ⟨.polynomial 116, [53, 22, 46], ⟨24, false, (9028/15625)⟩⟩, ⟨.polynomial 117, [54, 78, 46], ⟨25, false, (309431/500000)⟩⟩, ⟨.polynomial 118, [35, 78, 74], ⟨12, true, (18963/62500)⟩⟩, ⟨.polynomial 49, [16, 77, 74], ⟨28, true, (111917/250000)⟩⟩, ⟨.polynomial 50, [15, 24, 74], ⟨34, true, (145407/250000)⟩⟩, ⟨.polynomial 119, [30, 81, 40], ⟨13, true, (442159/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (442159/1000000)⟩, ⟨34, true, (145407/250000)⟩, ⟨28, true, (111917/250000)⟩, ⟨12, true, (18963/62500)⟩, ⟨25, false, (309431/500000)⟩, ⟨24, false, (9028/15625)⟩, ⟨578, true, (181771/1000000)⟩, ⟨25, true, (211349/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [31, 81, 22], ⟨39, true, (529831/1000000)⟩⟩, ⟨.polynomial 53, [29, 83, 25], ⟨14, true, (274681/500000)⟩⟩, ⟨.polynomial 53, [70, 30, 84], ⟨146, false, (122921/250000)⟩⟩, ⟨.polynomial 55, [86, 85, 26], ⟨15, true, (88331/200000)⟩⟩, ⟨.polynomial 157, [15, 59, 52], ⟨15, false, (80347/125000)⟩⟩, ⟨.polynomial 157, [1, 60, 53], ⟨57, false, (5791/10000)⟩⟩, ⟨.polynomial 158, [0, 86, 59], ⟨58, false, (18801/25000)⟩⟩, ⟨.polynomial 57, [89, 34, 45], ⟨18, true, (308787/500000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (308787/500000)⟩, ⟨58, false, (18801/25000)⟩, ⟨57, false, (5791/10000)⟩, ⟨15, false, (80347/125000)⟩, ⟨15, true, (88331/200000)⟩, ⟨146, false, (122921/250000)⟩, ⟨14, true, (274681/500000)⟩, ⟨39, true, (529831/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [51, 87, 84], ⟨234, true, (305849/1000000)⟩⟩, ⟨.polynomial 120, [63, 59, 51], ⟨123, false, (58317/125000)⟩⟩, ⟨.polynomial 159, [89, 87, 45], ⟨248, true, (285877/1000000)⟩⟩, ⟨.polynomial 121, [21, 61, 59], ⟨125, false, (719803/1000000)⟩⟩, ⟨.polynomial 60, [22, 89, 18], ⟨258, true, (258129/500000)⟩⟩, ⟨.polynomial 61, [59, 90, 50], ⟨128, true, (724367/1000000)⟩⟩, ⟨.polynomial 63, [90, 88, 39], ⟨345, true, (73573/200000)⟩⟩, ⟨.polynomial 122, [91, 57, 33], ⟨134, true, (643123/1000000)⟩⟩]
def state44 : List Endpoint := [⟨134, true, (643123/1000000)⟩, ⟨345, true, (73573/200000)⟩, ⟨128, true, (724367/1000000)⟩, ⟨258, true, (258129/500000)⟩, ⟨125, false, (719803/1000000)⟩, ⟨248, true, (285877/1000000)⟩, ⟨123, false, (58317/125000)⟩, ⟨234, true, (305849/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 160, [30, 13], ⟨145, true, (64933/500000)⟩⟩, ⟨.polynomial 65, [8], ⟨123, true, (305849/1000000)⟩⟩, ⟨.polynomial 65, [8], ⟨234, false, (58317/125000)⟩⟩, ⟨.polynomial 67, [4], ⟨135, false, (126427/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,8, true⟩, [90, 98, 102, 59, 22, 86], ⟨68, false, (59991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, true⟩, [91, 99, 103, 60, 26, 85], ⟨246, false, (567889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [92, 100, 104, 61, 22, 4], ⟨136, true, (98213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [93, 101, 105, 62, 21, 53], ⟨146, true, (150119/500000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (150119/500000)⟩, ⟨136, true, (98213/500000)⟩, ⟨246, false, (567889/1000000)⟩, ⟨68, false, (59991/250000)⟩, ⟨135, false, (126427/200000)⟩, ⟨234, false, (58317/125000)⟩, ⟨123, true, (305849/1000000)⟩, ⟨145, true, (64933/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨146, true, (150119/500000)⟩, ⟨136, true, (98213/500000)⟩, ⟨246, false, (567889/1000000)⟩, ⟨68, false, (59991/250000)⟩, ⟨135, false, (126427/200000)⟩, ⟨234, false, (58317/125000)⟩, ⟨123, true, (305849/1000000)⟩, ⟨145, true, (64933/500000)⟩, ⟨134, true, (643123/1000000)⟩, ⟨345, true, (73573/200000)⟩, ⟨128, true, (724367/1000000)⟩, ⟨258, true, (258129/500000)⟩, ⟨125, false, (719803/1000000)⟩, ⟨248, true, (285877/1000000)⟩, ⟨234, true, (305849/1000000)⟩, ⟨18, true, (308787/500000)⟩, ⟨58, false, (18801/25000)⟩, ⟨15, false, (80347/125000)⟩, ⟨15, true, (88331/200000)⟩, ⟨39, true, (529831/1000000)⟩, ⟨34, true, (145407/250000)⟩, ⟨28, true, (111917/250000)⟩, ⟨12, true, (18963/62500)⟩, ⟨25, false, (309431/500000)⟩, ⟨24, false, (9028/15625)⟩, ⟨25, true, (211349/500000)⟩, ⟨469, true, (386343/1000000)⟩, ⟨257, true, (241487/1000000)⟩, ⟨235, true, (76971/250000)⟩, ⟨245, true, (77371/200000)⟩, ⟨45, true, (358821/1000000)⟩, ⟨147, true, (162999/500000)⟩, ⟨27, true, (65417/250000)⟩, ⟨35, true, (118693/200000)⟩, ⟨48, true, (143923/500000)⟩, ⟨68, true, (2892/15625)⟩, ⟨46, true, (33661/200000)⟩, ⟨125, true, (559169/1000000)⟩, ⟨58, true, (235467/500000)⟩, ⟨489, true, (62619/500000)⟩, ⟨148, true, (86963/500000)⟩, ⟨378, true, (50137/500000)⟩, ⟨26, true, (3669/31250)⟩, ⟨189, true, (66251/500000)⟩, ⟨237, true, (119849/1000000)⟩, ⟨127, true, (398301/1000000)⟩, ⟨578, false, (13297/50000)⟩, ⟨37, false, (42897/125000)⟩, ⟨268, false, (267173/500000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (2844888339049/5500000000000)⟩, ⟨12, false, (88892181/251000000)⟩, ⟨169, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 25, 26, 27, 28, 29, 31, 33, 34, 37, 39, 40, 42, 43, 44, 45, 51, 52, 53, 56, 57, 58, 60, 63, 64, 67, 70, 77, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [60, 68, 72, 42, 34, 13, 40], ⟨468, true, (233239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [61, 69, 73, 43, 19, 38], ⟨156, true, (52563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [62, 70, 74, 44, 40, 13, 64], ⟨568, true, (4701/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [63, 71, 75, 45, 18, 13], ⟨168, true, (44049/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [63, 71, 74, 36, 34, 33, 67], ⟨457, true, (193627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [64, 72, 75, 37, 39, 18], ⟨478, true, (103153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,1, false⟩, [65, 73, 76, 38, 24, 43, 68], ⟨157, true, (337543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [66, 74, 77, 39, 22, 17], ⟨178, true, (9651/40000)⟩⟩]
def state46 : List Endpoint := [⟨178, true, (9651/40000)⟩, ⟨157, true, (337543/1000000)⟩, ⟨478, true, (103153/1000000)⟩, ⟨457, true, (193627/1000000)⟩, ⟨168, true, (44049/125000)⟩, ⟨568, true, (4701/12500)⟩, ⟨156, true, (52563/200000)⟩, ⟨468, true, (233239/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [66, 8, 80, 44, 78, 2, 0], ⟨678, true, (25479/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [66, 35, 80, 45, 29, 28], ⟨36, true, (86687/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 1,8, false⟩, [67, 36, 81, 46, 66, 50, 53], ⟨168, false, (234157/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 8,9, true⟩, [68, 37, 82, 47, 66, 50], ⟨689, false, (36577/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [29, 10, 84, 85, 44, 39, 57], ⟨267, true, (272427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [30, 11, 85, 86, 34, 24, 23], ⟨268, true, (248813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,2, false⟩, [70, 10, 49, 86, 36, 35], ⟨26, true, (129869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [20, 81, 84, 59, 40, 48, 45], ⟨57, true, (52291/125000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (52291/125000)⟩, ⟨26, true, (129869/1000000)⟩, ⟨268, true, (248813/500000)⟩, ⟨267, true, (272427/1000000)⟩, ⟨689, false, (36577/62500)⟩, ⟨168, false, (234157/500000)⟩, ⟨36, true, (86687/500000)⟩, ⟨678, true, (25479/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [21, 82, 85, 60, 1, 6, 52], ⟨67, true, (29683/200000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 0,5, false⟩, [65, 8, 84, 4, 40, 90, 33], ⟨57, false, (114643/200000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 0,6, false⟩, [66, 9, 85, 5, 68, 21], ⟨67, false, (181079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 2,1, false⟩, [67, 10, 86, 6, 87, 73], ⟨127, false, (119239/250000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,8, true⟩, [68, 11, 87, 7, 33, 19], ⟨478, true, (87/800)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 5,8, true⟩, [69, 12, 88, 8, 32, 18], ⟨578, true, (188537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, false⟩, [75, 17, 86, 88, 36, 50], ⟨237, true, (24271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [76, 18, 87, 89, 31, 88], ⟨137, true, (231901/1000000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (231901/1000000)⟩, ⟨237, true, (24271/200000)⟩, ⟨578, true, (188537/1000000)⟩, ⟨478, true, (87/800)⟩, ⟨127, false, (119239/250000)⟩, ⟨67, false, (181079/1000000)⟩, ⟨57, false, (114643/200000)⟩, ⟨67, true, (29683/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨137, true, (231901/1000000)⟩, ⟨237, true, (24271/200000)⟩, ⟨578, true, (188537/1000000)⟩, ⟨478, true, (87/800)⟩, ⟨127, false, (119239/250000)⟩, ⟨67, false, (181079/1000000)⟩, ⟨57, false, (114643/200000)⟩, ⟨67, true, (29683/200000)⟩, ⟨57, true, (52291/125000)⟩, ⟨26, true, (129869/1000000)⟩, ⟨268, true, (248813/500000)⟩, ⟨689, false, (36577/62500)⟩, ⟨168, false, (234157/500000)⟩, ⟨178, true, (9651/40000)⟩, ⟨157, true, (337543/1000000)⟩, ⟨168, true, (44049/125000)⟩, ⟨156, true, (52563/200000)⟩, ⟨468, true, (233239/1000000)⟩, ⟨136, true, (98213/500000)⟩, ⟨246, false, (567889/1000000)⟩, ⟨68, false, (59991/250000)⟩, ⟨135, false, (126427/200000)⟩, ⟨123, true, (305849/1000000)⟩, ⟨145, true, (64933/500000)⟩, ⟨345, true, (73573/200000)⟩, ⟨128, true, (724367/1000000)⟩, ⟨125, false, (719803/1000000)⟩, ⟨58, false, (18801/25000)⟩, ⟨28, true, (111917/250000)⟩, ⟨24, false, (9028/15625)⟩, ⟨25, true, (211349/500000)⟩, ⟨245, true, (77371/200000)⟩, ⟨45, true, (358821/1000000)⟩, ⟨147, true, (162999/500000)⟩, ⟨35, true, (118693/200000)⟩, ⟨48, true, (143923/500000)⟩, ⟨46, true, (33661/200000)⟩, ⟨125, true, (559169/1000000)⟩, ⟨378, true, (50137/500000)⟩, ⟨578, false, (13297/50000)⟩, ⟨37, false, (42897/125000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 20, 22, 23, 25, 26, 27, 28, 30, 31, 33, 34, 36, 40, 45, 48, 49, 53, 54, 55, 57, 58, 60, 61, 65, 70, 71, 73, 74, 75, 76, 77, 78, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [44, 2, 38, 51, 22, 37, 25], ⟨127, true, (442611/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,6, false⟩, [45, 3, 39, 52, 19, 17, 16], ⟨167, true, (241419/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,5, false⟩, [45, 15, 40, 2, 26, 25, 52], ⟨457, true, (19447/100000)⟩⟩, ⟨.polynomial 0, [12, 62, 58], ⟨12, true, (315869/1000000)⟩⟩, ⟨.polynomial 2, [64, 63, 20], ⟨15, true, (89763/200000)⟩⟩, ⟨.polynomial 75, [64, 12, 3], ⟨17, true, (241417/500000)⟩⟩, ⟨.polynomial 78, [7, 62, 59], ⟨234, true, (61471/200000)⟩⟩, ⟨.polynomial 126, [63, 61, 10], ⟨248, true, (1179/4000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (1179/4000)⟩, ⟨234, true, (61471/200000)⟩, ⟨17, true, (241417/500000)⟩, ⟨15, true, (89763/200000)⟩, ⟨12, true, (315869/1000000)⟩, ⟨457, true, (19447/100000)⟩, ⟨167, true, (241419/1000000)⟩, ⟨127, true, (442611/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [7, 62, 21], ⟨128, true, (388443/500000)⟩⟩, ⟨.polynomial 80, [55, 8, 63], ⟨178, false, (303719/1000000)⟩⟩, ⟨.polynomial 83, [63, 61, 7], ⟨345, true, (38047/100000)⟩⟩, ⟨.polynomial 84, [64, 11, 44], ⟨134, true, (650899/1000000)⟩⟩, ⟨.polynomial 161, [42, 47, 40, 44, 41], ⟨58, true, (30537/62500)⟩⟩, ⟨.polynomial 162, [22, 48, 41, 49, 42], ⟨68, true, (195099/1000000)⟩⟩, ⟨.polynomial 163, [10, 1, 42, 9, 61], ⟨25, true, (117947/250000)⟩⟩, ⟨.polynomial 6, [11, 1, 43, 74, 62], ⟨26, true, (34283/250000)⟩⟩]
def state50 : List Endpoint := [⟨26, true, (34283/250000)⟩, ⟨25, true, (117947/250000)⟩, ⟨68, true, (195099/1000000)⟩, ⟨58, true, (30537/62500)⟩, ⟨134, true, (650899/1000000)⟩, ⟨345, true, (38047/100000)⟩, ⟨178, false, (303719/1000000)⟩, ⟨128, true, (388443/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 164, [76, 10, 24, 75, 21], ⟨15, true, (18513/40000)⟩⟩, ⟨.polynomial 165, [2, 9, 45, 48, 46], ⟨258, true, (108081/200000)⟩⟩, ⟨.polynomial 10, [47, 64, 14, 10, 46], ⟨124, false, (875327/1000000)⟩⟩, ⟨.polynomial 127, [15, 1, 47, 56, 65], ⟨25, true, (501613/1000000)⟩⟩, ⟨.polynomial 166, [16, 74, 48, 19, 66], ⟨27, true, (271071/1000000)⟩⟩, ⟨.polynomial 167, [14, 58, 43, 52, 2], ⟨235, true, (331513/1000000)⟩⟩, ⟨.polynomial 13, [15, 73, 0, 75, 67], ⟨237, true, (5053/40000)⟩⟩, ⟨.polynomial 14, [11, 74, 76, 75, 68], ⟨137, true, (116719/500000)⟩⟩]
def state51 : List Endpoint := [⟨137, true, (116719/500000)⟩, ⟨237, true, (5053/40000)⟩, ⟨235, true, (331513/1000000)⟩, ⟨27, true, (271071/1000000)⟩, ⟨25, true, (501613/1000000)⟩, ⟨124, false, (875327/1000000)⟩, ⟨258, true, (108081/200000)⟩, ⟨15, true, (18513/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨137, true, (116719/500000)⟩, ⟨237, true, (5053/40000)⟩, ⟨235, true, (331513/1000000)⟩, ⟨27, true, (271071/1000000)⟩, ⟨25, true, (501613/1000000)⟩, ⟨124, false, (875327/1000000)⟩, ⟨15, true, (18513/40000)⟩, ⟨26, true, (34283/250000)⟩, ⟨134, true, (650899/1000000)⟩, ⟨345, true, (38047/100000)⟩, ⟨178, false, (303719/1000000)⟩, ⟨128, true, (388443/500000)⟩, ⟨248, true, (1179/4000)⟩, ⟨234, true, (61471/200000)⟩, ⟨17, true, (241417/500000)⟩, ⟨127, true, (442611/1000000)⟩, ⟨127, false, (119239/250000)⟩, ⟨57, false, (114643/200000)⟩, ⟨268, true, (248813/500000)⟩, ⟨689, false, (36577/62500)⟩, ⟨168, false, (234157/500000)⟩, ⟨157, true, (337543/1000000)⟩, ⟨468, true, (233239/1000000)⟩, ⟨246, false, (567889/1000000)⟩, ⟨68, false, (59991/250000)⟩, ⟨135, false, (126427/200000)⟩, ⟨123, true, (305849/1000000)⟩, ⟨145, true, (64933/500000)⟩, ⟨125, false, (719803/1000000)⟩, ⟨58, false, (18801/25000)⟩, ⟨147, true, (162999/500000)⟩, ⟨35, true, (118693/200000)⟩, ⟨46, true, (33661/200000)⟩, ⟨125, true, (559169/1000000)⟩, ⟨578, false, (13297/50000)⟩, ⟨37, false, (42897/125000)⟩, ⟨27, false, (331253/1000000)⟩, ⟨26, false, (168153/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨169, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 23, 28, 30, 34, 35, 36, 38, 41, 43, 44, 45, 46, 47, 50, 51, 57, 58, 60, 61, 63, 64, 65, 66, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 128, [31, 27, 6, 9, 25], ⟨45, true, (400487/1000000)⟩⟩, ⟨.polynomial 168, [3, 28, 34, 10, 26], ⟨245, true, (404659/1000000)⟩⟩, ⟨.polynomial 169, [4, 23, 35, 44, 27], ⟨257, true, (64821/250000)⟩⟩, ⟨.polynomial 130, [10, 25, 35, 21, 26], ⟨68, true, (101901/500000)⟩⟩, ⟨.polynomial 25, [53, 22, 0, 49, 24], ⟨26, true, (34823/250000)⟩⟩, ⟨.polynomial 25, [54, 23, 1, 50, 42], ⟨168, true, (387937/1000000)⟩⟩, ⟨.polynomial 25, [43, 26, 2, 51, 24], ⟨16, false, (120161/1000000)⟩⟩, ⟨.polynomial 26, [2, 46, 55, 52, 0], ⟨269, true, (35957/200000)⟩⟩]
def state52 : List Endpoint := [⟨269, true, (35957/200000)⟩, ⟨16, false, (120161/1000000)⟩, ⟨168, true, (387937/1000000)⟩, ⟨26, true, (34823/250000)⟩, ⟨68, true, (101901/500000)⟩, ⟨257, true, (64821/250000)⟩, ⟨245, true, (404659/1000000)⟩, ⟨45, true, (400487/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [4, 0, 56, 26, 27], ⟨26, true, (70843/500000)⟩⟩, ⟨.polynomial 170, [5, 48, 57, 3, 28], ⟨16, true, (47017/500000)⟩⟩, ⟨.polynomial 171, [13, 10, 24, 11, 26], ⟨37, true, (32569/125000)⟩⟩, ⟨.polynomial 172, [14, 41, 25, 57, 27], ⟨47, true, (139711/500000)⟩⟩, ⟨.polynomial 173, [15, 33, 26, 9, 28], ⟨57, true, (454317/1000000)⟩⟩, ⟨.polynomial 28, [27, 57, 60, 28, 23], ⟨27, true, (2267/8000)⟩⟩, ⟨.polynomial 28, [28, 58, 61, 29, 50], ⟨178, true, (12991/50000)⟩⟩, ⟨.polynomial 174, [3, 57, 2, 58, 50], ⟨457, true, (198841/1000000)⟩⟩]
def state53 : List Endpoint := [⟨457, true, (198841/1000000)⟩, ⟨178, true, (12991/50000)⟩, ⟨27, true, (2267/8000)⟩, ⟨57, true, (454317/1000000)⟩, ⟨47, true, (139711/500000)⟩, ⟨37, true, (32569/125000)⟩, ⟨16, true, (47017/500000)⟩, ⟨26, true, (70843/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 175, [4, 37, 30, 0, 33], ⟨147, true, (332029/1000000)⟩⟩, ⟨.polynomial 133, [63, 2, 61, 0, 33], ⟨478, true, (57701/500000)⟩⟩, ⟨.polynomial 100, [59, 3, 0, 58, 52], ⟨148, true, (12353/62500)⟩⟩, ⟨.polynomial 135, [0, 23, 30, 18, 31, 25, 48], ⟨124, true, (363473/500000)⟩⟩, ⟨.polynomial 136, [33, 10, 28, 11, 46, 52, 25], ⟨36, true, (3081/15625)⟩⟩, ⟨.polynomial 176, [19, 11, 48, 12, 1, 71, 49], ⟨46, true, (172349/1000000)⟩⟩, ⟨.polynomial 137, [3, 13, 33, 0, 34, 12, 46], ⟨124, true, (158037/200000)⟩⟩, ⟨.polynomial 137, [28, 47, 4, 14, 35, 13, 34], ⟨46, false, (24831/125000)⟩⟩]
def state54 : List Endpoint := [⟨46, false, (24831/125000)⟩, ⟨124, true, (158037/200000)⟩, ⟨46, true, (172349/1000000)⟩, ⟨36, true, (3081/15625)⟩, ⟨124, true, (363473/500000)⟩, ⟨148, true, (12353/62500)⟩, ⟨478, true, (57701/500000)⟩, ⟨147, true, (332029/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨46, false, (24831/125000)⟩, ⟨124, true, (158037/200000)⟩, ⟨36, true, (3081/15625)⟩, ⟨148, true, (12353/62500)⟩, ⟨27, true, (2267/8000)⟩, ⟨37, true, (32569/125000)⟩, ⟨16, true, (47017/500000)⟩, ⟨134, true, (650899/1000000)⟩, ⟨345, true, (38047/100000)⟩, ⟨248, true, (1179/4000)⟩, ⟨17, true, (241417/500000)⟩, ⟨57, false, (114643/200000)⟩, ⟨135, false, (126427/200000)⟩, ⟨145, true, (64933/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 3, 5, 10, 13, 14, 32, 33, 36, 38, 41, 49, 51, 62, 71, 74] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 31, [8, 6, 13, 2, 7, 16, 0], ⟨135, true, (613739/1000000)⟩⟩, ⟨.polynomial 31, [13, 1, 9, 7, 14, 3, 17], ⟨134, false, (690191/1000000)⟩⟩, ⟨.polynomial 104, [3, 17, 5, 6, 11, 12, 16], ⟨47, true, (323843/1000000)⟩⟩, ⟨.polynomial 177, [1, 14, 16, 8, 2, 0, 13], ⟨345, false, (67533/200000)⟩⟩]
def state55 : List Endpoint := [⟨345, false, (67533/200000)⟩, ⟨47, true, (323843/1000000)⟩, ⟨134, false, (690191/1000000)⟩, ⟨135, true, (613739/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBQR hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact false_of_endpoints (index := areaIndex (3,4,5))
    (l := 12) (u := 0) (low := (38047/100000)) (high := (67533/200000))
    hstate55 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBHP hBQR hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmppmpmm
