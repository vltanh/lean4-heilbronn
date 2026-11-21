module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppm

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9113451885173/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2710875915969/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((194574505837/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27071539/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((666530676173/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-299699705659/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (5829722054317/31375000000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (5829722054317/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-5829722054317/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 57, 51], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [45, 37, 27], ⟨349, true, (371807/1000000)⟩⟩, ⟨.polynomial 2, [75, 42, 73, 44, 17], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 3, [48, 41, 46, 43, 2], ⟨138, true, (104071/1000000)⟩⟩, ⟨.polynomial 4, [76, 25, 63, 46, 15], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 5, [24, 78, 41, 69, 0, 68, 15], ⟨137, true, (130007/1000000)⟩⟩, ⟨.polynomial 6, [58, 64, 36, 81, 57, 66, 18], ⟨126, true, (127571/1000000)⟩⟩, ⟨.polynomial 7, [52, 65, 37, 76, 47, 73, 16], ⟨346, true, (122941/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (122941/1000000)⟩, ⟨126, true, (127571/1000000)⟩, ⟨137, true, (130007/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨138, true, (104071/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨349, true, (371807/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 59, 48, 88, 79, 60, 16], ⟨16, true, (128873/1000000)⟩⟩, ⟨.polynomial 9, [80, 58, 46, 89, 77, 60, 17], ⟨69, true, (25317/250000)⟩⟩, ⟨.polynomial 10, [50, 60, 48, 62, 6, 61, 18], ⟨168, true, (120897/1000000)⟩⟩, ⟨.polynomial 11, [57, 88, 78, 68, 84, 62, 28], ⟨256, true, (46529/500000)⟩⟩, ⟨.polynomial 12, [10, 89, 77, 69, 80, 63, 29], ⟨269, true, (20929/200000)⟩⟩, ⟨.polynomial 13, [93, 53, 64, 85, 90, 58, 19], ⟨46, true, (123591/1000000)⟩⟩, ⟨.polynomial 14, [93, 54, 2, 86, 91, 56, 20], ⟨56, true, (138447/1000000)⟩⟩, ⟨.polynomial 15, [1, 11, 73, 60, 81, 55, 30], ⟨468, true, (120439/1000000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (120439/1000000)⟩, ⟨56, true, (138447/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨269, true, (20929/200000)⟩, ⟨256, true, (46529/500000)⟩, ⟨168, true, (120897/1000000)⟩, ⟨69, true, (25317/250000)⟩, ⟨16, true, (128873/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 12, 74, 58, 78, 56, 31], ⟨568, true, (67891/500000)⟩⟩, ⟨.polynomial 17, [84, 53, 50, 85, 80, 15, 18], ⟨47, true, (101829/1000000)⟩⟩, ⟨.polynomial 18, [97, 47, 81, 70, 94, 52, 31], ⟨257, true, (95357/1000000)⟩⟩, ⟨.polynomial 19, [92, 48, 82, 64, 89, 53, 32], ⟨357, true, (33041/200000)⟩⟩, ⟨.polynomial 20, [76, 48, 56, 72, 74, 49, 24], ⟨279, true, (21919/200000)⟩⟩, ⟨.polynomial 21, [64, 8, 71, 58, 76, 48, 29], ⟨689, true, (46687/500000)⟩⟩, ⟨.polynomial 22, [95, 41, 86, 58, 94, 42, 24], ⟨79, true, (57703/500000)⟩⟩, ⟨.polynomial 23, [94, 9, 15], ⟨34, true, (84883/250000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (84883/250000)⟩, ⟨79, true, (57703/500000)⟩, ⟨689, true, (46687/500000)⟩, ⟨279, true, (21919/200000)⟩, ⟨357, true, (33041/200000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨47, true, (101829/1000000)⟩, ⟨568, true, (67891/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 15, 64], ⟨13, true, (314873/1000000)⟩⟩, ⟨.polynomial 25, [96, 15, 62], ⟨39, true, (71817/250000)⟩⟩, ⟨.polynomial 26, [8, 87, 55], ⟨14, true, (287829/1000000)⟩⟩, ⟨.polynomial 27, [13, 85, 11], ⟨48, true, (33703/100000)⟩⟩, ⟨.polynomial 28, [10, 5, 54], ⟨49, true, (62047/200000)⟩⟩, ⟨.polynomial 29, [14, 87, 12], ⟨58, true, (367229/1000000)⟩⟩, ⟨.polynomial 30, [93, 7, 50], ⟨59, true, (150703/500000)⟩⟩, ⟨.polynomial 31, [88, 24, 71], ⟨123, true, (313571/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (313571/1000000)⟩, ⟨59, true, (150703/500000)⟩, ⟨58, true, (367229/1000000)⟩, ⟨49, true, (62047/200000)⟩, ⟨48, true, (33703/100000)⟩, ⟨14, true, (287829/1000000)⟩, ⟨39, true, (71817/250000)⟩, ⟨13, true, (314873/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [83, 79, 16], ⟨248, true, (306439/1000000)⟩⟩, ⟨.polynomial 33, [80, 20, 11], ⟨289, true, (291019/1000000)⟩⟩, ⟨.polynomial 34, [14, 70, 54], ⟨359, true, (70241/200000)⟩⟩, ⟨.polynomial 35, [10, 49], ⟨17, true, (23153/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 28, 22, 107, 99, 16, 69], ⟨567, true, (103799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [52, 77, 28, 108, 104, 83, 71], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 78, 29, 109, 8, 79, 60], ⟨568, true, (76607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 79, 30, 110, 16, 75, 58], ⟨679, true, (96157/1000000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (96157/1000000)⟩, ⟨568, true, (76607/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨567, true, (103799/1000000)⟩, ⟨17, true, (23153/200000)⟩, ⟨359, true, (70241/200000)⟩, ⟨289, true, (291019/1000000)⟩, ⟨248, true, (306439/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 69, 4, 22, 9, 71, 61], ⟨579, true, (118739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 64, 5, 104, 121, 94, 93], ⟨247, true, (3221/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 65, 6, 105, 119, 30, 35], ⟨267, true, (97881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 66, 7, 106, 19, 89, 88], ⟨347, true, (9909/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 67, 8, 107, 30, 6, 74], ⟨467, true, (73357/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [55, 4, 22, 108, 17, 77, 70], ⟨478, true, (136903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 35, 104, 37, 127, 14, 101], ⟨236, true, (60121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [56, 36, 105, 38, 58, 47], ⟨156, false, (139513/200000)⟩⟩]
def state5 : List Endpoint := [⟨156, false, (139513/200000)⟩, ⟨236, true, (60121/500000)⟩, ⟨478, true, (136903/1000000)⟩, ⟨467, true, (73357/500000)⟩, ⟨347, true, (9909/50000)⟩, ⟨267, true, (97881/1000000)⟩, ⟨247, true, (3221/15625)⟩, ⟨579, true, (118739/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨156, false, (139513/200000)⟩, ⟨236, true, (60121/500000)⟩, ⟨478, true, (136903/1000000)⟩, ⟨467, true, (73357/500000)⟩, ⟨347, true, (9909/50000)⟩, ⟨267, true, (97881/1000000)⟩, ⟨247, true, (3221/15625)⟩, ⟨679, true, (96157/1000000)⟩, ⟨568, true, (76607/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨567, true, (103799/1000000)⟩, ⟨359, true, (70241/200000)⟩, ⟨289, true, (291019/1000000)⟩, ⟨248, true, (306439/1000000)⟩, ⟨123, true, (313571/1000000)⟩, ⟨49, true, (62047/200000)⟩, ⟨14, true, (287829/1000000)⟩, ⟨39, true, (71817/250000)⟩, ⟨13, true, (314873/1000000)⟩, ⟨279, true, (21919/200000)⟩, ⟨357, true, (33041/200000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨47, true, (101829/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨256, true, (46529/500000)⟩, ⟨168, true, (120897/1000000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨137, true, (130007/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 22, 23, 27, 28, 29, 30, 34, 36, 37, 40, 42, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 71, 72, 74, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 99, 100, 101, 103, 106, 107, 111, 112, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 26, 71, 1, 89, 83, 79], ⟨56, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 27, 72, 2, 89, 19, 17], ⟨16, true, (159759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 28, 73, 3, 88, 83, 24], ⟨67, true, (60409/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [41, 29, 74, 4, 87, 20, 18], ⟨69, true, (9997/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [42, 30, 75, 5, 18, 76], ⟨126, true, (65353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [43, 31, 76, 6, 43], ⟨346, false, (111687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [44, 32, 77, 7, 43, 74], ⟨356, false, (243599/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [43, 70, 2, 8, 19, 65, 54], ⟨689, true, (120903/1000000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (120903/1000000)⟩, ⟨356, false, (243599/500000)⟩, ⟨346, false, (111687/250000)⟩, ⟨126, true, (65353/500000)⟩, ⟨69, true, (9997/62500)⟩, ⟨67, true, (60409/500000)⟩, ⟨16, true, (159759/1000000)⟩, ⟨56, true, (111917/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [43, 70, 13, 9, 21, 74, 10], ⟨468, true, (135593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [44, 71, 14, 10, 79, 37, 57], ⟨169, true, (3859/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 63, 37, 14, 21, 64, 59], ⟨579, true, (30099/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 63, 70, 15, 25, 83, 81], ⟨127, true, (32161/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 1, 71, 32, 30, 90, 88], ⟨17, true, (151447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [44, 2, 72, 33, 76, 64, 3], ⟨167, true, (58367/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [14, 0, 24, 64, 103, 102, 101], ⟨27, true, (106499/1000000)⟩⟩, ⟨.polynomial 36, [97, 13, 78], ⟨13, true, (345759/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (345759/1000000)⟩, ⟨27, true, (106499/1000000)⟩, ⟨167, true, (58367/500000)⟩, ⟨17, true, (151447/1000000)⟩, ⟨127, true, (32161/200000)⟩, ⟨579, true, (30099/250000)⟩, ⟨169, true, (3859/40000)⟩, ⟨468, true, (135593/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [98, 13, 78], ⟨37, true, (153409/500000)⟩⟩, ⟨.polynomial 38, [99, 13, 77], ⟨39, true, (10811/31250)⟩⟩, ⟨.polynomial 39, [41, 93, 9], ⟨48, true, (44023/125000)⟩⟩, ⟨.polynomial 40, [96, 6, 69], ⟨15, true, (337447/1000000)⟩⟩, ⟨.polynomial 41, [19, 95, 28], ⟨58, true, (14689/31250)⟩⟩, ⟨.polynomial 42, [19, 96, 46], ⟨18, true, (46707/125000)⟩⟩, ⟨.polynomial 43, [97, 18, 14], ⟨89, true, (74771/200000)⟩⟩, ⟨.polynomial 44, [24, 47, 52], ⟨235, true, (362573/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (362573/1000000)⟩, ⟨89, true, (74771/200000)⟩, ⟨18, true, (46707/125000)⟩, ⟨58, true, (14689/31250)⟩, ⟨15, true, (337447/1000000)⟩, ⟨48, true, (44023/125000)⟩, ⟨39, true, (10811/31250)⟩, ⟨37, true, (153409/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (362573/1000000)⟩, ⟨89, true, (74771/200000)⟩, ⟨18, true, (46707/125000)⟩, ⟨58, true, (14689/31250)⟩, ⟨15, true, (337447/1000000)⟩, ⟨48, true, (44023/125000)⟩, ⟨39, true, (10811/31250)⟩, ⟨37, true, (153409/500000)⟩, ⟨13, true, (345759/1000000)⟩, ⟨27, true, (106499/1000000)⟩, ⟨167, true, (58367/500000)⟩, ⟨17, true, (151447/1000000)⟩, ⟨127, true, (32161/200000)⟩, ⟨579, true, (30099/250000)⟩, ⟨468, true, (135593/1000000)⟩, ⟨356, false, (243599/500000)⟩, ⟨346, false, (111687/250000)⟩, ⟨126, true, (65353/500000)⟩, ⟨16, true, (159759/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨236, true, (60121/500000)⟩, ⟨467, true, (73357/500000)⟩, ⟨347, true, (9909/50000)⟩, ⟨247, true, (3221/15625)⟩, ⟨679, true, (96157/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨567, true, (103799/1000000)⟩, ⟨279, true, (21919/200000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 22, 23, 25, 27, 28, 30, 31, 33, 34, 43, 45, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [20, 17, 58], ⟨123, true, (85987/250000)⟩⟩, ⟨.polynomial 46, [67, 65, 15], ⟨248, true, (321593/1000000)⟩⟩, ⟨.polynomial 47, [25, 29, 50], ⟨249, true, (408739/1000000)⟩⟩, ⟨.polynomial 48, [31, 15, 50], ⟨125, true, (174581/500000)⟩⟩, ⟨.polynomial 1, [26, 58, 52], ⟨349, true, (19209/50000)⟩⟩, ⟨.polynomial 49, [54, 26, 15], ⟨146, true, (11139/31250)⟩⟩, ⟨.polynomial 50, [27, 54, 30], ⟨469, true, (335871/1000000)⟩⟩, ⟨.polynomial 51, [54, 33, 17], ⟨156, true, (313533/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (313533/1000000)⟩, ⟨469, true, (335871/1000000)⟩, ⟨146, true, (11139/31250)⟩, ⟨349, true, (19209/50000)⟩, ⟨125, true, (174581/500000)⟩, ⟨249, true, (408739/1000000)⟩, ⟨248, true, (321593/1000000)⟩, ⟨123, true, (85987/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [69, 63, 3, 64, 24], ⟨389, true, (19867/200000)⟩⟩, ⟨.polynomial 53, [69, 65, 68, 67, 24], ⟨138, true, (5943/50000)⟩⟩, ⟨.polynomial 4, [18, 56, 81, 70, 48], ⟨139, true, (61679/500000)⟩⟩, ⟨.polynomial 5, [56, 87, 65, 15, 0, 83, 48], ⟨137, true, (139569/1000000)⟩⟩, ⟨.polynomial 6, [79, 82, 6, 90, 78, 14, 51], ⟨126, true, (148827/1000000)⟩⟩, ⟨.polynomial 54, [79, 14, 6, 91, 10, 83, 52], ⟨269, true, (138139/1000000)⟩⟩, ⟨.polynomial 7, [76, 84, 8, 88, 72, 19, 50], ⟨346, true, (70773/500000)⟩⟩, ⟨.polynomial 55, [75, 85, 7, 89, 73, 18, 51], ⟨356, true, (162197/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (162197/1000000)⟩, ⟨346, true, (70773/500000)⟩, ⟨269, true, (138139/1000000)⟩, ⟨126, true, (148827/1000000)⟩, ⟨137, true, (139569/1000000)⟩, ⟨139, true, (61679/500000)⟩, ⟨138, true, (5943/50000)⟩, ⟨389, true, (19867/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [74, 14, 72, 83, 6, 82, 51], ⟨168, true, (128983/1000000)⟩⟩, ⟨.polynomial 11, [80, 96, 90, 37, 93, 83, 60], ⟨256, true, (98783/1000000)⟩⟩, ⟨.polynomial 13, [100, 76, 84, 26, 97, 80, 51], ⟨46, true, (66499/500000)⟩⟩, ⟨.polynomial 16, [38, 9, 89, 79, 22, 77, 60], ⟨568, true, (90591/500000)⟩⟩, ⟨.polynomial 17, [93, 74, 72, 26, 92, 15, 50], ⟨47, true, (55813/500000)⟩⟩, ⟨.polynomial 18, [102, 70, 93, 88, 30, 74, 61], ⟨257, true, (97571/1000000)⟩⟩, ⟨.polynomial 19, [98, 71, 94, 84, 29, 75, 62], ⟨357, true, (169767/1000000)⟩⟩, ⟨.polynomial 22, [99, 68, 27, 77, 31, 36, 54], ⟨79, true, (69749/500000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (69749/500000)⟩, ⟨357, true, (169767/1000000)⟩, ⟨257, true, (97571/1000000)⟩, ⟨47, true, (55813/500000)⟩, ⟨568, true, (90591/500000)⟩, ⟨46, true, (66499/500000)⟩, ⟨256, true, (98783/1000000)⟩, ⟨168, true, (128983/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [24, 69, 20, 78, 23, 37, 55], ⟨279, true, (122763/1000000)⟩⟩, ⟨.polynomial 23, [100, 6, 10], ⟨34, true, (45943/125000)⟩⟩, ⟨.polynomial 26, [5, 37, 75], ⟨14, true, (356073/1000000)⟩⟩, ⟨.polynomial 27, [8, 97, 41], ⟨48, true, (361591/1000000)⟩⟩, ⟨.polynomial 28, [7, 4, 76], ⟨49, true, (86031/250000)⟩⟩, ⟨.polynomial 29, [48, 99, 9], ⟨58, true, (15563/31250)⟩⟩, ⟨.polynomial 30, [102, 6, 43], ⟨59, true, (176447/500000)⟩⟩, ⟨.polynomial 31, [51, 18, 89], ⟨123, true, (362069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (362069/1000000)⟩, ⟨59, true, (176447/500000)⟩, ⟨58, true, (15563/31250)⟩, ⟨49, true, (86031/250000)⟩, ⟨48, true, (361591/1000000)⟩, ⟨14, true, (356073/1000000)⟩, ⟨34, true, (45943/125000)⟩, ⟨279, true, (122763/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 57, [10, 44, 79], ⟨125, true, (21961/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 18, 14, 108, 105, 10, 85], ⟨567, true, (21071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 18, 53, 109, 6, 95, 85], ⟨468, true, (142703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 19, 54, 110, 106, 24, 81], ⟨169, true, (6297/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 94, 54, 111, 12, 90, 81], ⟨679, true, (3111/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 95, 55, 112, 38, 28, 81], ⟨689, true, (134109/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [78, 87, 49, 17, 7, 88, 84], ⟨579, true, (62549/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 86, 50, 111, 121, 107, 106], ⟨247, true, (12907/62500)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (12907/62500)⟩, ⟨579, true, (62549/500000)⟩, ⟨689, true, (134109/1000000)⟩, ⟨679, true, (3111/31250)⟩, ⟨169, true, (6297/62500)⟩, ⟨468, true, (142703/1000000)⟩, ⟨567, true, (21071/200000)⟩, ⟨125, true, (21961/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨247, true, (12907/62500)⟩, ⟨579, true, (62549/500000)⟩, ⟨689, true, (134109/1000000)⟩, ⟨679, true, (3111/31250)⟩, ⟨169, true, (6297/62500)⟩, ⟨468, true, (142703/1000000)⟩, ⟨567, true, (21071/200000)⟩, ⟨125, true, (21961/62500)⟩, ⟨123, true, (362069/1000000)⟩, ⟨58, true, (15563/31250)⟩, ⟨49, true, (86031/250000)⟩, ⟨14, true, (356073/1000000)⟩, ⟨34, true, (45943/125000)⟩, ⟨279, true, (122763/1000000)⟩, ⟨79, true, (69749/500000)⟩, ⟨357, true, (169767/1000000)⟩, ⟨257, true, (97571/1000000)⟩, ⟨47, true, (55813/500000)⟩, ⟨46, true, (66499/500000)⟩, ⟨256, true, (98783/1000000)⟩, ⟨168, true, (128983/1000000)⟩, ⟨356, true, (162197/1000000)⟩, ⟨346, true, (70773/500000)⟩, ⟨269, true, (138139/1000000)⟩, ⟨126, true, (148827/1000000)⟩, ⟨137, true, (139569/1000000)⟩, ⟨146, true, (11139/31250)⟩, ⟨349, true, (19209/50000)⟩, ⟨15, true, (337447/1000000)⟩, ⟨39, true, (10811/31250)⟩, ⟨37, true, (153409/500000)⟩, ⟨13, true, (345759/1000000)⟩, ⟨27, true, (106499/1000000)⟩, ⟨17, true, (151447/1000000)⟩, ⟨16, true, (159759/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 44, 46, 47, 48, 49, 51, 58, 59, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 55, 33, 79, 18, 36, 26], ⟨467, true, (162743/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [46, 2, 15, 80, 13, 71, 28], ⟨347, true, (103247/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 22, 79, 36, 92, 10, 78], ⟨236, true, (15779/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [47, 23, 80, 37, 49, 40], ⟨156, false, (695779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 26, 77, 1, 91, 35, 15], ⟨16, true, (44733/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 27, 78, 2, 37, 35, 22], ⟨67, true, (67853/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [49, 28, 79, 3, 90, 35, 16], ⟨69, true, (88337/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [50, 29, 80, 4, 49, 77], ⟨356, false, (479243/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, false, (479243/1000000)⟩, ⟨69, true, (88337/500000)⟩, ⟨67, true, (67853/500000)⟩, ⟨16, true, (44733/250000)⟩, ⟨156, false, (695779/1000000)⟩, ⟨236, true, (15779/125000)⟩, ⟨347, true, (103247/500000)⟩, ⟨467, true, (162743/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 64, 70, 6, 74, 34, 12], ⟨167, true, (124587/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 10, 71, 24, 40, 37, 87], ⟨17, true, (165183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [48, 11, 72, 25, 18, 17, 82], ⟨127, true, (169613/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 17, 66, 99, 98, 97], ⟨27, true, (26861/250000)⟩⟩, ⟨.polynomial 36, [94, 7, 78], ⟨13, true, (91233/250000)⟩⟩, ⟨.polynomial 37, [95, 7, 78], ⟨37, true, (160853/500000)⟩⟩, ⟨.polynomial 38, [96, 7, 77], ⟨39, true, (181337/500000)⟩⟩, ⟨.polynomial 39, [33, 92, 20], ⟨48, true, (368701/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (368701/1000000)⟩, ⟨39, true, (181337/500000)⟩, ⟨37, true, (160853/500000)⟩, ⟨13, true, (91233/250000)⟩, ⟨27, true, (26861/250000)⟩, ⟨127, true, (169613/1000000)⟩, ⟨17, true, (165183/1000000)⟩, ⟨167, true, (124587/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [95, 6, 71], ⟨15, true, (351183/1000000)⟩⟩, ⟨.polynomial 42, [12, 94, 37], ⟨18, true, (80183/200000)⟩⟩, ⟨.polynomial 43, [95, 11, 20], ⟨89, true, (403783/1000000)⟩⟩, ⟨.polynomial 44, [16, 38, 40], ⟨235, true, (96803/250000)⟩⟩, ⟨.polynomial 45, [17, 44, 86], ⟨123, true, (368059/1000000)⟩⟩, ⟨.polynomial 58, [18, 44, 84], ⟨239, true, (357371/1000000)⟩⟩, ⟨.polynomial 46, [95, 93, 27], ⟨248, true, (328703/1000000)⟩⟩, ⟨.polynomial 47, [23, 36, 79], ⟨249, true, (16891/40000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (16891/40000)⟩, ⟨248, true, (328703/1000000)⟩, ⟨239, true, (357371/1000000)⟩, ⟨123, true, (368059/1000000)⟩, ⟨235, true, (96803/250000)⟩, ⟨89, true, (403783/1000000)⟩, ⟨18, true, (80183/200000)⟩, ⟨15, true, (351183/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [40, 13, 79], ⟨125, true, (45023/125000)⟩⟩, ⟨.polynomial 59, [23, 50, 82], ⟨134, true, (439063/1000000)⟩⟩, ⟨.polynomial 1, [24, 88, 82], ⟨349, true, (196247/500000)⟩⟩, ⟨.polynomial 49, [84, 26, 18], ⟨146, true, (38033/100000)⟩⟩, ⟨.polynomial 50, [27, 84, 31], ⟨469, true, (71059/200000)⟩⟩, ⟨.polynomial 51, [84, 35, 20], ⟨156, true, (161471/500000)⟩⟩, ⟨.polynomial 60, [106, 3, 8, 99, 73], ⟨389, true, (1651/15625)⟩⟩, ⟨.polynomial 53, [99, 95, 98, 97, 23], ⟨138, true, (120833/1000000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (120833/1000000)⟩, ⟨389, true, (1651/15625)⟩, ⟨156, true, (161471/500000)⟩, ⟨469, true, (71059/200000)⟩, ⟨146, true, (38033/100000)⟩, ⟨349, true, (196247/500000)⟩, ⟨134, true, (439063/1000000)⟩, ⟨125, true, (45023/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨138, true, (120833/1000000)⟩, ⟨389, true, (1651/15625)⟩, ⟨156, true, (161471/500000)⟩, ⟨469, true, (71059/200000)⟩, ⟨146, true, (38033/100000)⟩, ⟨349, true, (196247/500000)⟩, ⟨134, true, (439063/1000000)⟩, ⟨125, true, (45023/125000)⟩, ⟨249, true, (16891/40000)⟩, ⟨248, true, (328703/1000000)⟩, ⟨123, true, (368059/1000000)⟩, ⟨235, true, (96803/250000)⟩, ⟨89, true, (403783/1000000)⟩, ⟨18, true, (80183/200000)⟩, ⟨15, true, (351183/1000000)⟩, ⟨48, true, (368701/1000000)⟩, ⟨39, true, (181337/500000)⟩, ⟨37, true, (160853/500000)⟩, ⟨13, true, (91233/250000)⟩, ⟨27, true, (26861/250000)⟩, ⟨127, true, (169613/1000000)⟩, ⟨17, true, (165183/1000000)⟩, ⟨16, true, (44733/250000)⟩, ⟨236, true, (15779/125000)⟩, ⟨579, true, (62549/500000)⟩, ⟨468, true, (142703/1000000)⟩, ⟨58, true, (15563/31250)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 29, 33, 37, 41, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [18, 46, 70, 60, 38], ⟨139, true, (126059/1000000)⟩⟩, ⟨.polynomial 5, [46, 76, 55, 15, 0, 72, 38], ⟨137, true, (28377/200000)⟩⟩, ⟨.polynomial 61, [64, 23, 55, 19, 8, 73, 33], ⟨47, true, (115193/1000000)⟩⟩, ⟨.polynomial 6, [69, 72, 7, 80, 68, 16, 42], ⟨126, true, (155143/1000000)⟩⟩, ⟨.polynomial 54, [69, 16, 7, 81, 12, 73, 43], ⟨269, true, (72953/500000)⟩⟩, ⟨.polynomial 7, [11, 74, 9, 78, 63, 20, 41], ⟨346, true, (146739/1000000)⟩⟩, ⟨.polynomial 55, [66, 75, 8, 79, 64, 32, 42], ⟨356, true, (166813/1000000)⟩⟩, ⟨.polynomial 10, [65, 16, 63, 73, 7, 72, 42], ⟨168, true, (130263/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (130263/1000000)⟩, ⟨356, true, (166813/1000000)⟩, ⟨346, true, (146739/1000000)⟩, ⟨269, true, (72953/500000)⟩, ⟨126, true, (155143/1000000)⟩, ⟨47, true, (115193/1000000)⟩, ⟨137, true, (28377/200000)⟩, ⟨139, true, (126059/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 11, [70, 86, 80, 31, 83, 73, 51], ⟨256, true, (50021/500000)⟩⟩, ⟨.polynomial 13, [90, 67, 74, 27, 87, 15, 42], ⟨46, true, (33983/250000)⟩⟩, ⟨.polynomial 16, [37, 10, 79, 70, 36, 68, 51], ⟨568, true, (2903/15625)⟩⟩, ⟨.polynomial 18, [91, 60, 82, 77, 30, 64, 51], ⟨257, true, (48863/500000)⟩⟩, ⟨.polynomial 19, [87, 61, 83, 18, 29, 65, 52], ⟨357, true, (43103/250000)⟩⟩, ⟨.polynomial 22, [88, 58, 27, 67, 31, 37, 44], ⟨79, true, (145547/1000000)⟩⟩, ⟨.polynomial 56, [25, 59, 21, 68, 24, 38, 45], ⟨279, true, (131833/1000000)⟩⟩, ⟨.polynomial 23, [89, 5, 9], ⟨34, true, (375671/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (375671/1000000)⟩, ⟨279, true, (131833/1000000)⟩, ⟨79, true, (145547/1000000)⟩, ⟨357, true, (43103/250000)⟩, ⟨257, true, (48863/500000)⟩, ⟨568, true, (2903/15625)⟩, ⟨46, true, (33983/250000)⟩, ⟨256, true, (50021/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [13, 37, 65], ⟨14, true, (5834/15625)⟩⟩, ⟨.polynomial 27, [7, 86, 42], ⟨48, true, (74327/200000)⟩⟩, ⟨.polynomial 28, [15, 4, 66], ⟨49, true, (17687/50000)⟩⟩, ⟨.polynomial 29, [46, 88, 8], ⟨58, true, (251313/500000)⟩⟩, ⟨.polynomial 30, [91, 6, 44], ⟨59, true, (72729/200000)⟩⟩, ⟨.polynomial 31, [44, 17, 79], ⟨123, true, (599/1600)⟩⟩, ⟨.polynomial 57, [10, 42, 69], ⟨125, true, (360339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 17, 13, 97, 94, 10, 75], ⟨567, true, (106063/1000000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (106063/1000000)⟩, ⟨125, true, (360339/1000000)⟩, ⟨123, true, (599/1600)⟩, ⟨59, true, (72729/200000)⟩, ⟨58, true, (251313/500000)⟩, ⟨49, true, (17687/50000)⟩, ⟨48, true, (74327/200000)⟩, ⟨14, true, (5834/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 17, 51, 98, 6, 85, 75], ⟨468, true, (146029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 18, 52, 99, 95, 24, 71], ⟨169, true, (50721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 84, 48, 100, 12, 80, 71], ⟨679, true, (25101/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 85, 49, 101, 39, 28, 71], ⟨689, true, (70113/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 77, 49, 25, 7, 78, 74], ⟨579, true, (63213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 76, 50, 100, 110, 96, 95], ⟨247, true, (103327/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 77, 51, 101, 20, 58, 34], ⟨467, true, (83261/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [68, 2, 17, 102, 15, 93, 36], ⟨347, true, (209713/1000000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (209713/1000000)⟩, ⟨467, true, (83261/500000)⟩, ⟨247, true, (103327/500000)⟩, ⟨579, true, (63213/500000)⟩, ⟨689, true, (70113/500000)⟩, ⟨679, true, (25101/250000)⟩, ⟨169, true, (50721/500000)⟩, ⟨468, true, (146029/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 24, 101, 54, 114, 10, 100], ⟨236, true, (15969/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [69, 25, 102, 55, 71, 62], ⟨156, false, (86937/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 28, 99, 1, 113, 52, 17], ⟨16, true, (185589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 29, 100, 2, 54, 52, 32], ⟨67, true, (27827/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [71, 30, 101, 3, 112, 52, 17], ⟨69, true, (18147/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [72, 31, 102, 4, 71, 99], ⟨356, false, (59653/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 86, 92, 6, 96, 42, 12], ⟨167, true, (3187/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [69, 10, 93, 26, 57, 53, 109], ⟨17, true, (10659/62500)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (10659/62500)⟩, ⟨167, true, (3187/25000)⟩, ⟨356, false, (59653/125000)⟩, ⟨69, true, (18147/100000)⟩, ⟨67, true, (27827/200000)⟩, ⟨16, true, (185589/1000000)⟩, ⟨156, false, (86937/125000)⟩, ⟨236, true, (15969/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨17, true, (10659/62500)⟩, ⟨167, true, (3187/25000)⟩, ⟨356, false, (59653/125000)⟩, ⟨69, true, (18147/100000)⟩, ⟨67, true, (27827/200000)⟩, ⟨16, true, (185589/1000000)⟩, ⟨156, false, (86937/125000)⟩, ⟨236, true, (15969/125000)⟩, ⟨347, true, (209713/1000000)⟩, ⟨467, true, (83261/500000)⟩, ⟨247, true, (103327/500000)⟩, ⟨579, true, (63213/500000)⟩, ⟨689, true, (70113/500000)⟩, ⟨679, true, (25101/250000)⟩, ⟨468, true, (146029/1000000)⟩, ⟨567, true, (106063/1000000)⟩, ⟨125, true, (360339/1000000)⟩, ⟨123, true, (599/1600)⟩, ⟨58, true, (251313/500000)⟩, ⟨279, true, (131833/1000000)⟩, ⟨357, true, (43103/250000)⟩, ⟨257, true, (48863/500000)⟩, ⟨46, true, (33983/250000)⟩, ⟨256, true, (50021/500000)⟩, ⟨168, true, (130263/1000000)⟩, ⟨356, true, (166813/1000000)⟩, ⟨269, true, (72953/500000)⟩, ⟨126, true, (155143/1000000)⟩, ⟨137, true, (28377/200000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 25, 27, 28, 30, 31, 32, 33, 35, 36, 38, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [32, 11, 56, 20, 17, 16, 66], ⟨127, true, (173261/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 16, 50, 83, 82, 81], ⟨27, true, (53893/500000)⟩⟩, ⟨.polynomial 36, [78, 7, 62], ⟨13, true, (371589/1000000)⟩⟩, ⟨.polynomial 37, [79, 7, 62], ⟨37, true, (65027/200000)⟩⟩, ⟨.polynomial 38, [80, 7, 61], ⟨39, true, (36747/100000)⟩⟩, ⟨.polynomial 39, [27, 76, 19], ⟨48, true, (374961/1000000)⟩⟩, ⟨.polynomial 40, [79, 6, 55], ⟨15, true, (5571/15625)⟩⟩, ⟨.polynomial 42, [12, 78, 31], ⟨18, true, (102213/250000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (102213/250000)⟩, ⟨15, true, (5571/15625)⟩, ⟨48, true, (374961/1000000)⟩, ⟨39, true, (36747/100000)⟩, ⟨37, true, (65027/200000)⟩, ⟨13, true, (371589/1000000)⟩, ⟨27, true, (53893/500000)⟩, ⟨127, true, (173261/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [79, 11, 20], ⟨89, true, (51837/125000)⟩⟩, ⟨.polynomial 44, [16, 32, 34], ⟨235, true, (394607/1000000)⟩⟩, ⟨.polynomial 45, [17, 37, 70], ⟨123, true, (75179/200000)⟩⟩, ⟨.polynomial 58, [18, 37, 68], ⟨239, true, (183329/500000)⟩⟩, ⟨.polynomial 46, [79, 77, 26], ⟨248, true, (332029/1000000)⟩⟩, ⟨.polynomial 47, [23, 32, 63], ⟨249, true, (431487/1000000)⟩⟩, ⟨.polynomial 48, [35, 13, 63], ⟨125, true, (363987/1000000)⟩⟩, ⟨.polynomial 59, [23, 43, 66], ⟨134, true, (222299/500000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (222299/500000)⟩, ⟨125, true, (363987/1000000)⟩, ⟨249, true, (431487/1000000)⟩, ⟨248, true, (332029/1000000)⟩, ⟨239, true, (183329/500000)⟩, ⟨123, true, (75179/200000)⟩, ⟨235, true, (394607/1000000)⟩, ⟨89, true, (51837/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [24, 72, 66], ⟨349, true, (395713/1000000)⟩⟩, ⟨.polynomial 49, [68, 26, 18], ⟨146, true, (193501/500000)⟩⟩, ⟨.polynomial 50, [27, 68, 31], ⟨469, true, (179963/500000)⟩⟩, ⟨.polynomial 51, [68, 34, 20], ⟨156, true, (326543/1000000)⟩⟩, ⟨.polynomial 60, [90, 3, 8, 83, 57], ⟨389, true, (53713/500000)⟩⟩, ⟨.polynomial 53, [83, 79, 82, 81, 23], ⟨138, true, (1896/15625)⟩⟩, ⟨.polynomial 4, [19, 70, 94, 84, 62], ⟨139, true, (126997/1000000)⟩⟩, ⟨.polynomial 5, [70, 100, 79, 16, 0, 96, 62], ⟨137, true, (142773/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (142773/1000000)⟩, ⟨139, true, (126997/1000000)⟩, ⟨138, true, (1896/15625)⟩, ⟨389, true, (53713/500000)⟩, ⟨156, true, (326543/1000000)⟩, ⟨469, true, (179963/500000)⟩, ⟨146, true, (193501/500000)⟩, ⟨349, true, (395713/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [88, 24, 79, 20, 8, 97, 57], ⟨47, true, (117019/1000000)⟩⟩, ⟨.polynomial 6, [93, 96, 7, 104, 92, 17, 66], ⟨126, true, (156947/1000000)⟩⟩, ⟨.polynomial 54, [93, 17, 7, 105, 12, 97, 67], ⟨269, true, (37241/250000)⟩⟩, ⟨.polynomial 7, [11, 98, 9, 102, 87, 21, 65], ⟨346, true, (149019/1000000)⟩⟩, ⟨.polynomial 55, [90, 99, 8, 103, 88, 46, 66], ⟨356, true, (167827/1000000)⟩⟩, ⟨.polynomial 10, [89, 16, 87, 97, 7, 96, 66], ⟨168, true, (130803/1000000)⟩⟩, ⟨.polynomial 11, [94, 110, 104, 37, 107, 97, 75], ⟨256, true, (100361/1000000)⟩⟩, ⟨.polynomial 13, [114, 91, 98, 28, 111, 15, 66], ⟨46, true, (2753/20000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (2753/20000)⟩, ⟨256, true, (100361/1000000)⟩, ⟨168, true, (130803/1000000)⟩, ⟨356, true, (167827/1000000)⟩, ⟨346, true, (149019/1000000)⟩, ⟨269, true, (37241/250000)⟩, ⟨126, true, (156947/1000000)⟩, ⟨47, true, (117019/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 16, [61, 10, 103, 94, 50, 92, 75], ⟨568, true, (37323/200000)⟩⟩, ⟨.polynomial 18, [115, 84, 106, 101, 31, 88, 75], ⟨257, true, (48891/500000)⟩⟩, ⟨.polynomial 19, [111, 85, 107, 18, 30, 89, 76], ⟨357, true, (86829/500000)⟩⟩, ⟨.polynomial 22, [112, 82, 28, 91, 32, 46, 68], ⟨79, true, (147629/1000000)⟩⟩, ⟨.polynomial 56, [26, 83, 21, 92, 25, 47, 69], ⟨279, true, (134709/1000000)⟩⟩, ⟨.polynomial 23, [113, 5, 9], ⟨34, true, (379669/1000000)⟩⟩, ⟨.polynomial 26, [13, 38, 89], ⟨14, true, (380563/1000000)⟩⟩, ⟨.polynomial 27, [7, 110, 53], ⟨48, true, (376679/1000000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (376679/1000000)⟩, ⟨14, true, (380563/1000000)⟩, ⟨34, true, (379669/1000000)⟩, ⟨279, true, (134709/1000000)⟩, ⟨79, true, (147629/1000000)⟩, ⟨357, true, (86829/500000)⟩, ⟨257, true, (48891/500000)⟩, ⟨568, true, (37323/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨48, true, (376679/1000000)⟩, ⟨14, true, (380563/1000000)⟩, ⟨34, true, (379669/1000000)⟩, ⟨279, true, (134709/1000000)⟩, ⟨79, true, (147629/1000000)⟩, ⟨357, true, (86829/500000)⟩, ⟨257, true, (48891/500000)⟩, ⟨568, true, (37323/200000)⟩, ⟨46, true, (2753/20000)⟩, ⟨256, true, (100361/1000000)⟩, ⟨168, true, (130803/1000000)⟩, ⟨356, true, (167827/1000000)⟩, ⟨346, true, (149019/1000000)⟩, ⟨269, true, (37241/250000)⟩, ⟨126, true, (156947/1000000)⟩, ⟨47, true, (117019/1000000)⟩, ⟨137, true, (142773/1000000)⟩, ⟨139, true, (126997/1000000)⟩, ⟨389, true, (53713/500000)⟩, ⟨146, true, (193501/500000)⟩, ⟨349, true, (395713/1000000)⟩, ⟨89, true, (51837/125000)⟩, ⟨15, true, (5571/15625)⟩, ⟨39, true, (36747/100000)⟩, ⟨37, true, (65027/200000)⟩, ⟨13, true, (371589/1000000)⟩, ⟨27, true, (53893/500000)⟩, ⟨127, true, (173261/1000000)⟩, ⟨17, true, (10659/62500)⟩, ⟨16, true, (185589/1000000)⟩, ⟨236, true, (15969/125000)⟩, ⟨579, true, (63213/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 31, 33, 35, 36, 37, 38, 39, 40, 45, 47, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [15, 4, 53], ⟨49, true, (22353/62500)⟩⟩, ⟨.polynomial 29, [33, 75, 8], ⟨58, true, (503449/1000000)⟩⟩, ⟨.polynomial 30, [78, 6, 33], ⟨59, true, (73411/200000)⟩⟩, ⟨.polynomial 31, [33, 17, 66], ⟨123, true, (377699/1000000)⟩⟩, ⟨.polynomial 57, [10, 31, 56], ⟨125, true, (364043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 17, 13, 84, 81, 10, 62], ⟨567, true, (26609/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 17, 38, 85, 6, 72, 62], ⟨468, true, (147317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 18, 39, 86, 82, 24, 58], ⟨169, true, (101681/1000000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (101681/1000000)⟩, ⟨468, true, (147317/1000000)⟩, ⟨567, true, (26609/250000)⟩, ⟨125, true, (364043/1000000)⟩, ⟨123, true, (377699/1000000)⟩, ⟨59, true, (73411/200000)⟩, ⟨58, true, (503449/1000000)⟩, ⟨49, true, (22353/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 71, 37, 87, 12, 67, 58], ⟨679, true, (100697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [55, 72, 38, 88, 30, 27, 58], ⟨689, true, (142387/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 64, 38, 25, 7, 65, 61], ⟨579, true, (126847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 63, 39, 87, 97, 83, 82], ⟨247, true, (206709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 64, 40, 88, 20, 45, 31], ⟨467, true, (20963/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [55, 2, 17, 89, 15, 80, 33], ⟨347, true, (26387/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 24, 88, 43, 101, 10, 87], ⟨236, true, (64081/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [56, 25, 89, 44, 58, 49], ⟨156, false, (695377/1000000)⟩⟩]
def state29 : List Endpoint := [⟨156, false, (695377/1000000)⟩, ⟨236, true, (64081/500000)⟩, ⟨347, true, (26387/125000)⟩, ⟨467, true, (20963/125000)⟩, ⟨247, true, (206709/1000000)⟩, ⟨579, true, (126847/1000000)⟩, ⟨689, true, (142387/1000000)⟩, ⟨679, true, (100697/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 28, 86, 1, 100, 41, 17], ⟨16, true, (188097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 29, 87, 2, 43, 41, 32], ⟨67, true, (28041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [58, 30, 88, 3, 99, 41, 17], ⟨69, true, (183067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [59, 31, 89, 4, 58, 86], ⟨356, false, (476679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 73, 79, 6, 83, 39, 12], ⟨167, true, (64153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 10, 80, 26, 46, 43, 96], ⟨17, true, (539/3125)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [57, 11, 81, 27, 18, 17, 91], ⟨127, true, (34887/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 17, 75, 108, 107, 106], ⟨27, true, (26971/250000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (26971/250000)⟩, ⟨127, true, (34887/200000)⟩, ⟨17, true, (539/3125)⟩, ⟨167, true, (64153/500000)⟩, ⟨356, false, (476679/1000000)⟩, ⟨69, true, (183067/1000000)⟩, ⟨67, true, (28041/200000)⟩, ⟨16, true, (188097/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [103, 7, 87], ⟨13, true, (374097/1000000)⟩⟩, ⟨.polynomial 37, [104, 7, 87], ⟨37, true, (65241/200000)⟩⟩, ⟨.polynomial 38, [105, 7, 86], ⟨39, true, (369067/1000000)⟩⟩, ⟨.polynomial 39, [35, 101, 20], ⟨48, true, (377967/1000000)⟩⟩, ⟨.polynomial 40, [104, 6, 80], ⟨15, true, (4481/12500)⟩⟩, ⟨.polynomial 42, [12, 103, 39], ⟨18, true, (4119/10000)⟩⟩, ⟨.polynomial 43, [104, 11, 20], ⟨89, true, (209227/500000)⟩⟩, ⟨.polynomial 44, [16, 40, 42], ⟨235, true, (7927/20000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (7927/20000)⟩, ⟨89, true, (209227/500000)⟩, ⟨18, true, (4119/10000)⟩, ⟨15, true, (4481/12500)⟩, ⟨48, true, (377967/1000000)⟩, ⟨39, true, (369067/1000000)⟩, ⟨37, true, (65241/200000)⟩, ⟨13, true, (374097/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨235, true, (7927/20000)⟩, ⟨89, true, (209227/500000)⟩, ⟨18, true, (4119/10000)⟩, ⟨15, true, (4481/12500)⟩, ⟨48, true, (377967/1000000)⟩, ⟨39, true, (369067/1000000)⟩, ⟨37, true, (65241/200000)⟩, ⟨13, true, (374097/1000000)⟩, ⟨27, true, (26971/250000)⟩, ⟨127, true, (34887/200000)⟩, ⟨17, true, (539/3125)⟩, ⟨167, true, (64153/500000)⟩, ⟨356, false, (476679/1000000)⟩, ⟨16, true, (188097/1000000)⟩, ⟨236, true, (64081/500000)⟩, ⟨347, true, (26387/125000)⟩, ⟨467, true, (20963/125000)⟩, ⟨247, true, (206709/1000000)⟩, ⟨579, true, (126847/1000000)⟩, ⟨679, true, (100697/1000000)⟩, ⟨468, true, (147317/1000000)⟩, ⟨567, true, (26609/250000)⟩, ⟨58, true, (503449/1000000)⟩, ⟨279, true, (134709/1000000)⟩, ⟨257, true, (48891/500000)⟩, ⟨269, true, (37241/250000)⟩, ⟨126, true, (156947/1000000)⟩, ⟨137, true, (142773/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 23, 25, 26, 30, 35, 38, 45, 46, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [14, 26, 59], ⟨123, true, (378109/1000000)⟩⟩, ⟨.polynomial 58, [15, 26, 57], ⟨239, true, (185063/500000)⟩⟩, ⟨.polynomial 46, [68, 66, 22], ⟨248, true, (333317/1000000)⟩⟩, ⟨.polynomial 47, [20, 26, 52], ⟨249, true, (217209/500000)⟩⟩, ⟨.polynomial 48, [28, 13, 52], ⟨125, true, (365217/1000000)⟩⟩, ⟨.polynomial 59, [20, 32, 55], ⟨134, true, (446869/1000000)⟩⟩, ⟨.polynomial 1, [21, 61, 55], ⟨349, true, (49637/125000)⟩⟩, ⟨.polynomial 49, [57, 23, 18], ⟨146, true, (38901/100000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (38901/100000)⟩, ⟨349, true, (49637/125000)⟩, ⟨134, true, (446869/1000000)⟩, ⟨125, true, (365217/1000000)⟩, ⟨249, true, (217209/500000)⟩, ⟨248, true, (333317/1000000)⟩, ⟨239, true, (185063/500000)⟩, ⟨123, true, (378109/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [24, 57, 27], ⟨469, true, (361401/1000000)⟩⟩, ⟨.polynomial 51, [57, 30, 20], ⟨156, true, (163871/500000)⟩⟩, ⟨.polynomial 60, [79, 3, 8, 72, 46], ⟨389, true, (10811/100000)⟩⟩, ⟨.polynomial 53, [72, 68, 71, 70, 23], ⟨138, true, (121483/1000000)⟩⟩, ⟨.polynomial 4, [19, 59, 83, 73, 51], ⟨139, true, (127351/1000000)⟩⟩, ⟨.polynomial 5, [59, 89, 68, 16, 0, 85, 51], ⟨137, true, (28619/200000)⟩⟩, ⟨.polynomial 61, [77, 24, 68, 20, 8, 86, 46], ⟨47, true, (29421/250000)⟩⟩, ⟨.polynomial 6, [82, 85, 7, 93, 81, 17, 55], ⟨126, true, (39393/250000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (39393/250000)⟩, ⟨47, true, (29421/250000)⟩, ⟨137, true, (28619/200000)⟩, ⟨139, true, (127351/1000000)⟩, ⟨138, true, (121483/1000000)⟩, ⟨389, true, (10811/100000)⟩, ⟨156, true, (163871/500000)⟩, ⟨469, true, (361401/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [82, 17, 7, 94, 12, 86, 56], ⟨269, true, (37493/250000)⟩⟩, ⟨.polynomial 7, [11, 87, 9, 91, 76, 21, 54], ⟨346, true, (149919/1000000)⟩⟩, ⟨.polynomial 55, [79, 88, 8, 92, 77, 40, 55], ⟨356, true, (168077/1000000)⟩⟩, ⟨.polynomial 10, [78, 16, 76, 86, 7, 85, 55], ⟨168, true, (32751/250000)⟩⟩, ⟨.polynomial 11, [83, 99, 93, 34, 96, 86, 64], ⟨256, true, (3139/31250)⟩⟩, ⟨.polynomial 13, [103, 80, 87, 28, 100, 15, 55], ⟨46, true, (138323/1000000)⟩⟩, ⟨.polynomial 16, [50, 10, 92, 83, 44, 81, 64], ⟨568, true, (186779/1000000)⟩⟩, ⟨.polynomial 18, [104, 73, 95, 90, 31, 77, 64], ⟨257, true, (48899/500000)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (48899/500000)⟩, ⟨568, true, (186779/1000000)⟩, ⟨46, true, (138323/1000000)⟩, ⟨256, true, (3139/31250)⟩, ⟨168, true, (32751/250000)⟩, ⟨356, true, (168077/1000000)⟩, ⟨346, true, (149919/1000000)⟩, ⟨269, true, (37493/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [100, 74, 96, 18, 30, 78, 65], ⟨357, true, (87057/500000)⟩⟩, ⟨.polynomial 22, [101, 71, 28, 80, 32, 43, 57], ⟨79, true, (18547/125000)⟩⟩, ⟨.polynomial 56, [26, 72, 21, 81, 25, 44, 58], ⟨279, true, (5421/40000)⟩⟩, ⟨.polynomial 23, [102, 5, 9], ⟨34, true, (190621/500000)⟩⟩, ⟨.polynomial 26, [13, 38, 78], ⟨14, true, (95791/250000)⟩⟩, ⟨.polynomial 27, [7, 99, 49], ⟨48, true, (4733/12500)⟩⟩, ⟨.polynomial 28, [15, 4, 79], ⟨49, true, (17953/50000)⟩⟩, ⟨.polynomial 29, [59, 101, 8], ⟨58, true, (503613/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (503613/1000000)⟩, ⟨49, true, (17953/50000)⟩, ⟨48, true, (4733/12500)⟩, ⟨14, true, (95791/250000)⟩, ⟨34, true, (190621/500000)⟩, ⟨279, true, (5421/40000)⟩, ⟨79, true, (18547/125000)⟩, ⟨357, true, (87057/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [104, 6, 50], ⟨59, true, (368223/1000000)⟩⟩, ⟨.polynomial 31, [47, 17, 92], ⟨123, true, (189367/500000)⟩⟩, ⟨.polynomial 57, [10, 43, 82], ⟨125, true, (365233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 17, 13, 110, 107, 10, 88], ⟨567, true, (53289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 17, 64, 111, 6, 98, 88], ⟨468, true, (73887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 18, 65, 112, 108, 24, 84], ⟨169, true, (25443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 97, 51, 113, 12, 93, 84], ⟨679, true, (100803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 98, 52, 114, 40, 28, 84], ⟨689, true, (71583/500000)⟩⟩]
def state36 : List Endpoint := [⟨689, true, (71583/500000)⟩, ⟨679, true, (100803/1000000)⟩, ⟨169, true, (25443/250000)⟩, ⟨468, true, (73887/500000)⟩, ⟨567, true, (53289/500000)⟩, ⟨125, true, (365233/1000000)⟩, ⟨123, true, (189367/500000)⟩, ⟨59, true, (368223/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨689, true, (71583/500000)⟩, ⟨679, true, (100803/1000000)⟩, ⟨169, true, (25443/250000)⟩, ⟨468, true, (73887/500000)⟩, ⟨567, true, (53289/500000)⟩, ⟨125, true, (365233/1000000)⟩, ⟨123, true, (189367/500000)⟩, ⟨59, true, (368223/1000000)⟩, ⟨58, true, (503613/1000000)⟩, ⟨49, true, (17953/50000)⟩, ⟨14, true, (95791/250000)⟩, ⟨34, true, (190621/500000)⟩, ⟨279, true, (5421/40000)⟩, ⟨79, true, (18547/125000)⟩, ⟨357, true, (87057/500000)⟩, ⟨257, true, (48899/500000)⟩, ⟨46, true, (138323/1000000)⟩, ⟨256, true, (3139/31250)⟩, ⟨168, true, (32751/250000)⟩, ⟨356, true, (168077/1000000)⟩, ⟨346, true, (149919/1000000)⟩, ⟨269, true, (37493/250000)⟩, ⟨126, true, (39393/250000)⟩, ⟨47, true, (29421/250000)⟩, ⟨137, true, (28619/200000)⟩, ⟨146, true, (38901/100000)⟩, ⟨349, true, (49637/125000)⟩, ⟨15, true, (4481/12500)⟩, ⟨39, true, (369067/1000000)⟩, ⟨37, true, (65241/200000)⟩, ⟨13, true, (374097/1000000)⟩, ⟨27, true, (26971/250000)⟩, ⟨17, true, (539/3125)⟩, ⟨16, true, (188097/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 43, 45, 46, 47, 48, 50, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 56, 32, 23, 7, 57, 53], ⟨579, true, (7937/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 55, 33, 79, 89, 75, 74], ⟨247, true, (206729/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 56, 34, 80, 18, 37, 27], ⟨467, true, (84041/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [47, 2, 16, 81, 14, 72, 29], ⟨347, true, (4233/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 22, 80, 37, 93, 10, 79], ⟨236, true, (12829/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [48, 23, 81, 38, 50, 41], ⟨156, false, (695333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 26, 78, 1, 92, 36, 16], ⟨16, true, (47253/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 27, 79, 2, 38, 36, 30], ⟨67, true, (17569/125000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (17569/125000)⟩, ⟨16, true, (47253/250000)⟩, ⟨156, false, (695333/1000000)⟩, ⟨236, true, (12829/100000)⟩, ⟨347, true, (4233/20000)⟩, ⟨467, true, (84041/500000)⟩, ⟨247, true, (206729/1000000)⟩, ⟨579, true, (7937/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [50, 28, 80, 3, 91, 36, 17], ⟨69, true, (91809/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [51, 29, 81, 4, 50, 78], ⟨356, false, (476509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 65, 71, 6, 75, 35, 12], ⟨167, true, (128561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 10, 72, 25, 41, 38, 88], ⟨17, true, (43299/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [49, 11, 73, 26, 18, 17, 83], ⟨127, true, (43703/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 17, 67, 100, 99, 98], ⟨27, true, (21583/200000)⟩⟩, ⟨.polynomial 36, [95, 7, 79], ⟨13, true, (93753/250000)⟩⟩, ⟨.polynomial 37, [96, 7, 79], ⟨37, true, (40819/125000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (40819/125000)⟩, ⟨13, true, (93753/250000)⟩, ⟨27, true, (21583/200000)⟩, ⟨127, true, (43703/250000)⟩, ⟨17, true, (43299/250000)⟩, ⟨167, true, (128561/1000000)⟩, ⟨356, false, (476509/1000000)⟩, ⟨69, true, (91809/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [97, 7, 78], ⟨39, true, (184809/500000)⟩⟩, ⟨.polynomial 39, [33, 93, 20], ⟨48, true, (379097/1000000)⟩⟩, ⟨.polynomial 40, [96, 6, 72], ⟨15, true, (89799/250000)⟩⟩, ⟨.polynomial 42, [12, 95, 37], ⟨18, true, (51627/125000)⟩⟩, ⟨.polynomial 43, [96, 11, 20], ⟨89, true, (52473/125000)⟩⟩, ⟨.polynomial 44, [16, 38, 40], ⟨235, true, (79363/200000)⟩⟩, ⟨.polynomial 45, [17, 44, 87], ⟨123, true, (189431/500000)⟩⟩, ⟨.polynomial 58, [18, 44, 85], ⟨239, true, (185631/500000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (185631/500000)⟩, ⟨123, true, (189431/500000)⟩, ⟨235, true, (79363/200000)⟩, ⟨89, true, (52473/125000)⟩, ⟨18, true, (51627/125000)⟩, ⟨15, true, (89799/250000)⟩, ⟨48, true, (379097/1000000)⟩, ⟨39, true, (184809/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [96, 94, 27], ⟨248, true, (166887/500000)⟩⟩, ⟨.polynomial 47, [23, 37, 80], ⟨249, true, (217627/500000)⟩⟩, ⟨.polynomial 48, [41, 13, 80], ⟨125, true, (36561/100000)⟩⟩, ⟨.polynomial 59, [23, 51, 83], ⟨134, true, (89549/200000)⟩⟩, ⟨.polynomial 1, [24, 89, 83], ⟨349, true, (7953/20000)⟩⟩, ⟨.polynomial 49, [85, 26, 18], ⟨146, true, (389643/1000000)⟩⟩, ⟨.polynomial 50, [27, 85, 31], ⟨469, true, (72377/200000)⟩⟩, ⟨.polynomial 51, [85, 35, 20], ⟨156, true, (328139/1000000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (328139/1000000)⟩, ⟨469, true, (72377/200000)⟩, ⟨146, true, (389643/1000000)⟩, ⟨349, true, (7953/20000)⟩, ⟨134, true, (89549/200000)⟩, ⟨125, true, (36561/100000)⟩, ⟨249, true, (217627/500000)⟩, ⟨248, true, (166887/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨156, true, (328139/1000000)⟩, ⟨469, true, (72377/200000)⟩, ⟨146, true, (389643/1000000)⟩, ⟨349, true, (7953/20000)⟩, ⟨134, true, (89549/200000)⟩, ⟨125, true, (36561/100000)⟩, ⟨249, true, (217627/500000)⟩, ⟨248, true, (166887/500000)⟩, ⟨239, true, (185631/500000)⟩, ⟨123, true, (189431/500000)⟩, ⟨235, true, (79363/200000)⟩, ⟨89, true, (52473/125000)⟩, ⟨18, true, (51627/125000)⟩, ⟨15, true, (89799/250000)⟩, ⟨48, true, (379097/1000000)⟩, ⟨39, true, (184809/500000)⟩, ⟨37, true, (40819/125000)⟩, ⟨13, true, (93753/250000)⟩, ⟨27, true, (21583/200000)⟩, ⟨127, true, (43703/250000)⟩, ⟨17, true, (43299/250000)⟩, ⟨356, false, (476509/1000000)⟩, ⟨16, true, (47253/250000)⟩, ⟨236, true, (12829/100000)⟩, ⟨579, true, (7937/62500)⟩, ⟨468, true, (73887/500000)⟩, ⟨58, true, (503613/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 31, 35, 40, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [68, 3, 8, 61, 35], ⟨389, true, (27087/250000)⟩⟩, ⟨.polynomial 53, [61, 57, 60, 59, 22], ⟨138, true, (60763/500000)⟩⟩, ⟨.polynomial 4, [19, 48, 72, 62, 40], ⟨139, true, (3187/25000)⟩⟩, ⟨.polynomial 5, [48, 78, 57, 16, 0, 74, 40], ⟨137, true, (71607/500000)⟩⟩, ⟨.polynomial 61, [66, 24, 57, 20, 8, 75, 35], ⟨47, true, (58963/500000)⟩⟩, ⟨.polynomial 6, [71, 74, 7, 82, 70, 17, 44], ⟨126, true, (39447/250000)⟩⟩, ⟨.polynomial 54, [71, 17, 7, 83, 12, 75, 45], ⟨269, true, (150299/1000000)⟩⟩, ⟨.polynomial 7, [11, 76, 9, 80, 65, 21, 43], ⟨346, true, (30049/200000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (30049/200000)⟩, ⟨269, true, (150299/1000000)⟩, ⟨126, true, (39447/250000)⟩, ⟨47, true, (58963/500000)⟩, ⟨137, true, (71607/500000)⟩, ⟨139, true, (3187/25000)⟩, ⟨138, true, (60763/500000)⟩, ⟨389, true, (27087/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [68, 77, 8, 81, 66, 34, 44], ⟨356, true, (84073/500000)⟩⟩, ⟨.polynomial 10, [67, 16, 65, 75, 7, 74, 44], ⟨168, true, (5243/40000)⟩⟩, ⟨.polynomial 11, [72, 88, 82, 33, 85, 75, 53], ⟨256, true, (4019/40000)⟩⟩, ⟨.polynomial 13, [92, 69, 76, 28, 89, 15, 44], ⟨46, true, (8661/62500)⟩⟩, ⟨.polynomial 16, [39, 10, 81, 72, 38, 70, 53], ⟨568, true, (2919/15625)⟩⟩, ⟨.polynomial 18, [93, 62, 84, 79, 31, 66, 53], ⟨257, true, (97803/1000000)⟩⟩, ⟨.polynomial 19, [89, 63, 85, 18, 30, 67, 54], ⟨357, true, (4357/25000)⟩⟩, ⟨.polynomial 22, [90, 60, 28, 69, 32, 39, 46], ⟨79, true, (74323/500000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (74323/500000)⟩, ⟨357, true, (4357/25000)⟩, ⟨257, true, (97803/1000000)⟩, ⟨568, true, (2919/15625)⟩, ⟨46, true, (8661/62500)⟩, ⟨256, true, (4019/40000)⟩, ⟨168, true, (5243/40000)⟩, ⟨356, true, (84073/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [26, 61, 21, 70, 25, 40, 47], ⟨279, true, (33947/250000)⟩⟩, ⟨.polynomial 23, [91, 5, 9], ⟨34, true, (381821/1000000)⟩⟩, ⟨.polynomial 26, [13, 38, 67], ⟨14, true, (192061/500000)⟩⟩, ⟨.polynomial 27, [7, 88, 44], ⟨48, true, (7587/20000)⟩⟩, ⟨.polynomial 28, [15, 4, 68], ⟨49, true, (89893/250000)⟩⟩, ⟨.polynomial 29, [48, 90, 8], ⟨58, true, (10073/20000)⟩⟩, ⟨.polynomial 30, [93, 6, 46], ⟨59, true, (184319/500000)⟩⟩, ⟨.polynomial 31, [46, 17, 81], ⟨123, true, (189539/500000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (189539/500000)⟩, ⟨59, true, (184319/500000)⟩, ⟨58, true, (10073/20000)⟩, ⟨49, true, (89893/250000)⟩, ⟨48, true, (7587/20000)⟩, ⟨14, true, (192061/500000)⟩, ⟨34, true, (381821/1000000)⟩, ⟨279, true, (33947/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [10, 43, 71], ⟨125, true, (73123/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 17, 13, 99, 96, 10, 77], ⟨567, true, (10663/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 17, 53, 100, 6, 87, 77], ⟨468, true, (147933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 54, 101, 97, 24, 73], ⟨169, true, (20361/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [69, 86, 50, 102, 12, 82, 73], ⟨679, true, (100841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 87, 51, 103, 40, 28, 73], ⟨689, true, (143443/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [70, 79, 50, 25, 7, 80, 76], ⟨579, true, (127043/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 78, 51, 102, 112, 98, 97], ⟨247, true, (206737/1000000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (206737/1000000)⟩, ⟨579, true, (127043/1000000)⟩, ⟨689, true, (143443/1000000)⟩, ⟨679, true, (100841/1000000)⟩, ⟨169, true, (20361/200000)⟩, ⟨468, true, (147933/1000000)⟩, ⟨567, true, (10663/100000)⟩, ⟨125, true, (73123/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 79, 52, 103, 20, 60, 34], ⟨467, true, (168207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [70, 2, 17, 104, 15, 95, 36], ⟨347, true, (211859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 24, 103, 56, 116, 10, 102], ⟨236, true, (32083/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [71, 25, 104, 57, 73, 64], ⟨156, false, (695317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 28, 101, 1, 115, 53, 17], ⟨16, true, (94673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 29, 102, 2, 55, 53, 32], ⟨67, true, (14067/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 30, 103, 3, 114, 53, 17], ⟨69, true, (45953/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [74, 31, 104, 4, 73, 101], ⟨356, false, (238227/500000)⟩⟩]
def state45 : List Endpoint := [⟨356, false, (238227/500000)⟩, ⟨69, true, (45953/250000)⟩, ⟨67, true, (14067/100000)⟩, ⟨16, true, (94673/500000)⟩, ⟨156, false, (695317/1000000)⟩, ⟨236, true, (32083/250000)⟩, ⟨347, true, (211859/1000000)⟩, ⟨467, true, (168207/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨356, false, (238227/500000)⟩, ⟨69, true, (45953/250000)⟩, ⟨67, true, (14067/100000)⟩, ⟨16, true, (94673/500000)⟩, ⟨156, false, (695317/1000000)⟩, ⟨236, true, (32083/250000)⟩, ⟨347, true, (211859/1000000)⟩, ⟨467, true, (168207/1000000)⟩, ⟨247, true, (206737/1000000)⟩, ⟨579, true, (127043/1000000)⟩, ⟨689, true, (143443/1000000)⟩, ⟨679, true, (100841/1000000)⟩, ⟨169, true, (20361/200000)⟩, ⟨468, true, (147933/1000000)⟩, ⟨567, true, (10663/100000)⟩, ⟨125, true, (73123/200000)⟩, ⟨123, true, (189539/500000)⟩, ⟨58, true, (10073/20000)⟩, ⟨279, true, (33947/250000)⟩, ⟨357, true, (4357/25000)⟩, ⟨257, true, (97803/1000000)⟩, ⟨46, true, (8661/62500)⟩, ⟨256, true, (4019/40000)⟩, ⟨168, true, (5243/40000)⟩, ⟨356, true, (84073/500000)⟩, ⟨269, true, (150299/1000000)⟩, ⟨126, true, (39447/250000)⟩, ⟨137, true, (71607/500000)⟩, ⟨146, true, (389643/1000000)⟩, ⟨15, true, (89799/250000)⟩, ⟨13, true, (93753/250000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 23, 25, 26, 28, 29, 30, 31, 33, 34, 36, 42, 53, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 52, 58, 6, 62, 28, 12], ⟨167, true, (128643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 10, 59, 20, 31, 30, 75], ⟨17, true, (173457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [36, 11, 60, 21, 18, 17, 70], ⟨127, true, (21867/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 17, 54, 87, 86, 85], ⟨27, true, (26981/250000)⟩⟩, ⟨.polynomial 36, [82, 7, 66], ⟨13, true, (187673/500000)⟩⟩, ⟨.polynomial 37, [83, 7, 66], ⟨37, true, (32667/100000)⟩⟩, ⟨.polynomial 38, [84, 7, 65], ⟨39, true, (92453/250000)⟩⟩, ⟨.polynomial 39, [28, 80, 20], ⟨48, true, (379509/1000000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (379509/1000000)⟩, ⟨39, true, (92453/250000)⟩, ⟨37, true, (32667/100000)⟩, ⟨13, true, (187673/500000)⟩, ⟨27, true, (26981/250000)⟩, ⟨127, true, (21867/125000)⟩, ⟨17, true, (173457/1000000)⟩, ⟨167, true, (128643/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [83, 6, 59], ⟨15, true, (359457/1000000)⟩⟩, ⟨.polynomial 42, [12, 82, 32], ⟨18, true, (413421/1000000)⟩⟩, ⟨.polynomial 43, [83, 11, 20], ⟨89, true, (84051/200000)⟩⟩, ⟨.polynomial 44, [16, 33, 35], ⟨235, true, (396953/1000000)⟩⟩, ⟨.polynomial 45, [17, 38, 74], ⟨123, true, (4739/12500)⟩⟩, ⟨.polynomial 58, [18, 38, 72], ⟨239, true, (371631/1000000)⟩⟩, ⟨.polynomial 46, [83, 81, 27], ⟨248, true, (333933/1000000)⟩⟩, ⟨.polynomial 47, [23, 33, 67], ⟨249, true, (17421/40000)⟩⟩]
def state47 : List Endpoint := [⟨249, true, (17421/40000)⟩, ⟨248, true, (333933/1000000)⟩, ⟨239, true, (371631/1000000)⟩, ⟨123, true, (4739/12500)⟩, ⟨235, true, (396953/1000000)⟩, ⟨89, true, (84051/200000)⟩, ⟨18, true, (413421/1000000)⟩, ⟨15, true, (359457/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [36, 13, 67], ⟨125, true, (365739/1000000)⟩⟩, ⟨.polynomial 59, [23, 44, 70], ⟨134, true, (448073/1000000)⟩⟩, ⟨.polynomial 1, [24, 76, 70], ⟨349, true, (397859/1000000)⟩⟩, ⟨.polynomial 49, [72, 26, 18], ⟨146, true, (7797/20000)⟩⟩, ⟨.polynomial 50, [27, 72, 31], ⟨469, true, (5657/15625)⟩⟩, ⟨.polynomial 51, [72, 35, 20], ⟨156, true, (328273/1000000)⟩⟩, ⟨.polynomial 60, [94, 3, 8, 87, 61], ⟨389, true, (108429/1000000)⟩⟩, ⟨.polynomial 53, [87, 83, 86, 85, 23], ⟨138, true, (6077/50000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (6077/50000)⟩, ⟨389, true, (108429/1000000)⟩, ⟨156, true, (328273/1000000)⟩, ⟨469, true, (5657/15625)⟩, ⟨146, true, (7797/20000)⟩, ⟨349, true, (397859/1000000)⟩, ⟨134, true, (448073/1000000)⟩, ⟨125, true, (365739/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 4, [19, 74, 98, 88, 66], ⟨139, true, (127527/1000000)⟩⟩, ⟨.polynomial 5, [74, 104, 83, 16, 0, 100, 66], ⟨137, true, (71629/500000)⟩⟩, ⟨.polynomial 61, [92, 24, 83, 20, 8, 101, 61], ⟨47, true, (23603/200000)⟩⟩, ⟨.polynomial 6, [97, 100, 7, 108, 96, 17, 70], ⟨126, true, (157863/1000000)⟩⟩, ⟨.polynomial 54, [97, 17, 7, 109, 12, 101, 71], ⟨269, true, (150411/1000000)⟩⟩, ⟨.polynomial 7, [11, 102, 9, 106, 91, 21, 69], ⟨346, true, (75181/500000)⟩⟩, ⟨.polynomial 55, [94, 103, 8, 107, 92, 47, 70], ⟨356, true, (168167/1000000)⟩⟩, ⟨.polynomial 10, [93, 16, 91, 101, 7, 100, 70], ⟨168, true, (131099/1000000)⟩⟩]
def state49 : List Endpoint := [⟨168, true, (131099/1000000)⟩, ⟨356, true, (168167/1000000)⟩, ⟨346, true, (75181/500000)⟩, ⟨269, true, (150411/1000000)⟩, ⟨126, true, (157863/1000000)⟩, ⟨47, true, (23603/200000)⟩, ⟨137, true, (71629/500000)⟩, ⟨139, true, (127527/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨168, true, (131099/1000000)⟩, ⟨356, true, (168167/1000000)⟩, ⟨346, true, (75181/500000)⟩, ⟨269, true, (150411/1000000)⟩, ⟨126, true, (157863/1000000)⟩, ⟨47, true, (23603/200000)⟩, ⟨137, true, (71629/500000)⟩, ⟨139, true, (127527/1000000)⟩, ⟨138, true, (6077/50000)⟩, ⟨389, true, (108429/1000000)⟩, ⟨146, true, (7797/20000)⟩, ⟨349, true, (397859/1000000)⟩, ⟨134, true, (448073/1000000)⟩, ⟨125, true, (365739/1000000)⟩, ⟨123, true, (4739/12500)⟩, ⟨235, true, (396953/1000000)⟩, ⟨89, true, (84051/200000)⟩, ⟨15, true, (359457/1000000)⟩, ⟨39, true, (92453/250000)⟩, ⟨37, true, (32667/100000)⟩, ⟨13, true, (187673/500000)⟩, ⟨27, true, (26981/250000)⟩, ⟨127, true, (21867/125000)⟩, ⟨17, true, (173457/1000000)⟩, ⟨16, true, (94673/500000)⟩, ⟨236, true, (32083/250000)⟩, ⟨579, true, (127043/1000000)⟩, ⟨468, true, (147933/1000000)⟩, ⟨58, true, (10073/20000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 35, 37, 41, 45, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 13, [83, 60, 67, 20, 80, 12, 35], ⟨46, true, (138669/1000000)⟩⟩, ⟨.polynomial 16, [30, 9, 72, 63, 29, 61, 44], ⟨568, true, (93413/500000)⟩⟩, ⟨.polynomial 18, [84, 53, 75, 70, 23, 57, 44], ⟨257, true, (19561/200000)⟩⟩, ⟨.polynomial 19, [80, 54, 76, 15, 22, 58, 45], ⟨357, true, (174339/1000000)⟩⟩, ⟨.polynomial 22, [81, 51, 21, 60, 24, 30, 37], ⟨79, true, (18593/125000)⟩⟩, ⟨.polynomial 56, [20, 52, 18, 61, 19, 31, 38], ⟨279, true, (33969/250000)⟩⟩, ⟨.polynomial 23, [82, 5, 8], ⟨34, true, (382031/1000000)⟩⟩, ⟨.polynomial 26, [12, 30, 58], ⟨14, true, (48059/125000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (48059/125000)⟩, ⟨34, true, (382031/1000000)⟩, ⟨279, true, (33969/250000)⟩, ⟨79, true, (18593/125000)⟩, ⟨357, true, (174339/1000000)⟩, ⟨257, true, (19561/200000)⟩, ⟨568, true, (93413/500000)⟩, ⟨46, true, (138669/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [7, 79, 35], ⟨48, true, (189801/500000)⟩⟩, ⟨.polynomial 28, [14, 4, 59], ⟨49, true, (359759/1000000)⟩⟩, ⟨.polynomial 29, [39, 81, 8], ⟨58, true, (25183/50000)⟩⟩, ⟨.polynomial 30, [84, 6, 37], ⟨59, true, (368787/1000000)⟩⟩, ⟨.polynomial 31, [37, 16, 72], ⟨123, true, (75839/200000)⟩⟩, ⟨.polynomial 57, [10, 35, 62], ⟨125, true, (365741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 16, 13, 90, 87, 10, 68], ⟨567, true, (106649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 16, 44, 91, 6, 78, 68], ⟨468, true, (36997/250000)⟩⟩]
def state51 : List Endpoint := [⟨468, true, (36997/250000)⟩, ⟨567, true, (106649/1000000)⟩, ⟨125, true, (365741/1000000)⟩, ⟨123, true, (75839/200000)⟩, ⟨59, true, (368787/1000000)⟩, ⟨58, true, (25183/50000)⟩, ⟨49, true, (359759/1000000)⟩, ⟨48, true, (189801/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 17, 45, 92, 88, 23, 64], ⟨169, true, (101817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 77, 41, 93, 12, 73, 64], ⟨679, true, (50427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [61, 78, 42, 94, 34, 27, 64], ⟨689, true, (7177/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 70, 42, 24, 7, 71, 67], ⟨579, true, (127061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 69, 43, 93, 103, 89, 88], ⟨247, true, (206739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 70, 44, 94, 20, 51, 31], ⟨467, true, (168249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [61, 2, 17, 95, 15, 86, 33], ⟨347, true, (6623/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 23, 94, 47, 107, 10, 93], ⟨236, true, (128347/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (128347/1000000)⟩, ⟨347, true, (6623/31250)⟩, ⟨467, true, (168249/1000000)⟩, ⟨247, true, (206739/1000000)⟩, ⟨579, true, (127061/1000000)⟩, ⟨689, true, (7177/50000)⟩, ⟨679, true, (50427/500000)⟩, ⟨169, true, (101817/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [62, 24, 95, 48, 64, 55], ⟨156, false, (43457/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 27, 92, 1, 106, 45, 17], ⟨16, true, (189467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 28, 93, 2, 47, 45, 31], ⟨67, true, (14071/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [64, 29, 94, 3, 105, 45, 17], ⟨69, true, (91941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [65, 30, 95, 4, 64, 92], ⟨356, false, (238217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 79, 85, 6, 89, 39, 12], ⟨167, true, (12867/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [62, 10, 86, 26, 50, 47, 102], ⟨17, true, (173553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [63, 11, 87, 27, 18, 17, 97], ⟨127, true, (87489/500000)⟩⟩]
def state53 : List Endpoint := [⟨127, true, (87489/500000)⟩, ⟨17, true, (173553/1000000)⟩, ⟨167, true, (12867/100000)⟩, ⟨356, false, (238217/500000)⟩, ⟨69, true, (91941/500000)⟩, ⟨67, true, (14071/100000)⟩, ⟨16, true, (189467/1000000)⟩, ⟨156, false, (43457/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨127, true, (87489/500000)⟩, ⟨17, true, (173553/1000000)⟩, ⟨167, true, (12867/100000)⟩, ⟨356, false, (238217/500000)⟩, ⟨69, true, (91941/500000)⟩, ⟨67, true, (14071/100000)⟩, ⟨16, true, (189467/1000000)⟩, ⟨156, false, (43457/62500)⟩, ⟨236, true, (128347/1000000)⟩, ⟨347, true, (6623/31250)⟩, ⟨467, true, (168249/1000000)⟩, ⟨247, true, (206739/1000000)⟩, ⟨579, true, (127061/1000000)⟩, ⟨689, true, (7177/50000)⟩, ⟨679, true, (50427/500000)⟩, ⟨468, true, (36997/250000)⟩, ⟨567, true, (106649/1000000)⟩, ⟨58, true, (25183/50000)⟩, ⟨279, true, (33969/250000)⟩, ⟨257, true, (19561/200000)⟩, ⟨46, true, (138669/1000000)⟩, ⟨168, true, (131099/1000000)⟩, ⟨269, true, (150411/1000000)⟩, ⟨137, true, (71629/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 26, 29, 31, 32, 35, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 16, 44, 77, 76, 75], ⟨27, true, (13491/125000)⟩⟩, ⟨.polynomial 36, [72, 7, 56], ⟨13, true, (375467/1000000)⟩⟩, ⟨.polynomial 37, [73, 7, 56], ⟨37, true, (32671/100000)⟩⟩, ⟨.polynomial 38, [74, 7, 55], ⟨39, true, (184941/500000)⟩⟩, ⟨.polynomial 39, [24, 70, 19], ⟨48, true, (379657/1000000)⟩⟩, ⟨.polynomial 40, [73, 6, 49], ⟨15, true, (359553/1000000)⟩⟩, ⟨.polynomial 42, [12, 72, 27], ⟨18, true, (206783/500000)⟩⟩, ⟨.polynomial 43, [73, 11, 20], ⟨89, true, (210211/500000)⟩⟩]
def state54 : List Endpoint := [⟨89, true, (210211/500000)⟩, ⟨18, true, (206783/500000)⟩, ⟨15, true, (359553/1000000)⟩, ⟨48, true, (379657/1000000)⟩, ⟨39, true, (184941/500000)⟩, ⟨37, true, (32671/100000)⟩, ⟨13, true, (375467/1000000)⟩, ⟨27, true, (13491/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 58, [16, 30, 60], ⟨239, true, (185879/500000)⟩⟩, ⟨.polynomial 46, [71, 69, 24], ⟨248, true, (83497/250000)⟩⟩, ⟨.polynomial 47, [21, 28, 55], ⟨249, true, (87123/200000)⟩⟩, ⟨.polynomial 48, [30, 11, 55], ⟨125, true, (365783/1000000)⟩⟩, ⟨.polynomial 59, [21, 35, 58], ⟨134, true, (224097/500000)⟩⟩, ⟨.polynomial 1, [22, 64, 58], ⟨349, true, (24871/62500)⟩⟩, ⟨.polynomial 49, [60, 24, 16], ⟨146, true, (389919/1000000)⟩⟩, ⟨.polynomial 50, [25, 60, 29], ⟨469, true, (362103/1000000)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (362103/1000000)⟩, ⟨146, true, (389919/1000000)⟩, ⟨349, true, (24871/62500)⟩, ⟨134, true, (224097/500000)⟩, ⟨125, true, (365783/1000000)⟩, ⟨249, true, (87123/200000)⟩, ⟨248, true, (83497/250000)⟩, ⟨239, true, (185879/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [60, 32, 18], ⟨156, true, (328319/1000000)⟩⟩, ⟨.polynomial 60, [82, 3, 8, 75, 49], ⟨389, true, (54229/500000)⟩⟩, ⟨.polynomial 53, [75, 71, 74, 73, 21], ⟨138, true, (24309/200000)⟩⟩, ⟨.polynomial 4, [17, 62, 86, 76, 54], ⟨139, true, (15943/125000)⟩⟩, ⟨.polynomial 5, [62, 92, 71, 14, 0, 88, 54], ⟨137, true, (71637/500000)⟩⟩, ⟨.polynomial 61, [80, 22, 71, 18, 8, 89, 49], ⟨47, true, (118047/1000000)⟩⟩, ⟨.polynomial 6, [85, 88, 7, 96, 84, 15, 58], ⟨126, true, (15789/100000)⟩⟩, ⟨.polynomial 54, [85, 15, 7, 97, 12, 89, 59], ⟨269, true, (150449/1000000)⟩⟩]
def state56 : List Endpoint := [⟨269, true, (150449/1000000)⟩, ⟨126, true, (15789/100000)⟩, ⟨47, true, (118047/1000000)⟩, ⟨137, true, (71637/500000)⟩, ⟨139, true, (15943/125000)⟩, ⟨138, true, (24309/200000)⟩, ⟨389, true, (54229/500000)⟩, ⟨156, true, (328319/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [11, 90, 9, 94, 79, 19, 57], ⟨346, true, (37601/250000)⟩⟩, ⟨.polynomial 55, [82, 91, 8, 95, 80, 42, 58], ⟨356, true, (84087/500000)⟩⟩, ⟨.polynomial 10, [81, 16, 79, 89, 7, 88, 58], ⟨168, true, (32777/250000)⟩⟩, ⟨.polynomial 11, [86, 102, 96, 35, 99, 89, 67], ⟨256, true, (100487/1000000)⟩⟩, ⟨.polynomial 13, [106, 83, 90, 26, 103, 15, 58], ⟨46, true, (138703/1000000)⟩⟩, ⟨.polynomial 16, [53, 10, 95, 86, 46, 84, 67], ⟨568, true, (186829/1000000)⟩⟩, ⟨.polynomial 19, [102, 76, 98, 17, 27, 80, 67], ⟨357, true, (174361/1000000)⟩⟩, ⟨.polynomial 22, [103, 73, 25, 82, 29, 43, 59], ⟨79, true, (7439/50000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (7439/50000)⟩, ⟨357, true, (174361/1000000)⟩, ⟨568, true, (186829/1000000)⟩, ⟨46, true, (138703/1000000)⟩, ⟨256, true, (100487/1000000)⟩, ⟨168, true, (32777/250000)⟩, ⟨356, true, (84087/500000)⟩, ⟨346, true, (37601/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 23, [103, 3, 7], ⟨34, true, (382107/1000000)⟩⟩, ⟨.polynomial 26, [11, 34, 79], ⟨14, true, (1923/5000)⟩⟩, ⟨.polynomial 27, [5, 100, 49], ⟨48, true, (379691/1000000)⟩⟩, ⟨.polynomial 28, [13, 3, 80], ⟨49, true, (359827/1000000)⟩⟩, ⟨.polynomial 29, [60, 102, 6], ⟨58, true, (503663/1000000)⟩⟩, ⟨.polynomial 30, [105, 5, 49], ⟨59, true, (368841/1000000)⟩⟩, ⟨.polynomial 31, [46, 15, 93], ⟨123, true, (379237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 14, 10, 110, 107, 8, 88], ⟨567, true, (3333/31250)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (3333/31250)⟩, ⟨123, true, (379237/1000000)⟩, ⟨59, true, (368841/1000000)⟩, ⟨58, true, (503663/1000000)⟩, ⟨49, true, (359827/1000000)⟩, ⟨48, true, (379691/1000000)⟩, ⟨14, true, (1923/5000)⟩, ⟨34, true, (382107/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 14, 64, 111, 5, 98, 88], ⟨468, true, (148007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 15, 65, 112, 108, 21, 84], ⟨169, true, (101821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 97, 48, 113, 34, 24, 83], ⟨689, true, (5743/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [80, 89, 44, 21, 5, 90, 86], ⟨579, true, (31767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 88, 45, 112, 15, 69, 29], ⟨467, true, (21033/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [79, 1, 13, 113, 12, 104, 31], ⟨347, true, (52991/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 19, 112, 52, 125, 7, 111], ⟨236, true, (4011/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [80, 20, 113, 53, 82, 73], ⟨156, false, (69531/100000)⟩⟩]
def state59 : List Endpoint := [⟨156, false, (69531/100000)⟩, ⟨236, true, (4011/31250)⟩, ⟨347, true, (52991/250000)⟩, ⟨467, true, (21033/125000)⟩, ⟨579, true, (31767/250000)⟩, ⟨689, true, (5743/40000)⟩, ⟨169, true, (101821/1000000)⟩, ⟨468, true, (148007/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨156, false, (69531/100000)⟩, ⟨236, true, (4011/31250)⟩, ⟨347, true, (52991/250000)⟩, ⟨467, true, (21033/125000)⟩, ⟨579, true, (31767/250000)⟩, ⟨689, true, (5743/40000)⟩, ⟨169, true, (101821/1000000)⟩, ⟨468, true, (148007/1000000)⟩, ⟨567, true, (3333/31250)⟩, ⟨123, true, (379237/1000000)⟩, ⟨58, true, (503663/1000000)⟩, ⟨49, true, (359827/1000000)⟩, ⟨14, true, (1923/5000)⟩, ⟨357, true, (174361/1000000)⟩, ⟨46, true, (138703/1000000)⟩, ⟨256, true, (100487/1000000)⟩, ⟨168, true, (32777/250000)⟩, ⟨356, true, (84087/500000)⟩, ⟨346, true, (37601/250000)⟩, ⟨269, true, (150449/1000000)⟩, ⟨126, true, (15789/100000)⟩, ⟨47, true, (118047/1000000)⟩, ⟨137, true, (71637/500000)⟩, ⟨146, true, (389919/1000000)⟩, ⟨125, true, (365783/1000000)⟩, ⟨15, true, (359553/1000000)⟩, ⟨39, true, (184941/500000)⟩, ⟨37, true, (32671/100000)⟩, ⟨13, true, (375467/1000000)⟩, ⟨27, true, (13491/125000)⟩, ⟨257, true, (19561/200000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 36, 42, 44, 45, 46, 47, 67, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 18, 68, 1, 82, 28, 12], ⟨16, true, (189511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 19, 69, 2, 30, 28, 22], ⟨67, true, (35181/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [40, 20, 70, 3, 81, 28, 13], ⟨69, true, (183907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [41, 21, 71, 4, 40, 68], ⟨356, false, (476427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 55, 61, 6, 65, 27, 10], ⟨167, true, (128679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 9, 62, 18, 33, 30, 78], ⟨17, true, (43397/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [39, 10, 63, 19, 15, 30, 73], ⟨127, true, (174993/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 2, 15, 57, 90, 89, 88], ⟨27, true, (107929/1000000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (107929/1000000)⟩, ⟨127, true, (174993/1000000)⟩, ⟨17, true, (43397/250000)⟩, ⟨167, true, (128679/1000000)⟩, ⟨356, false, (476427/1000000)⟩, ⟨69, true, (183907/1000000)⟩, ⟨67, true, (35181/250000)⟩, ⟨16, true, (189511/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [85, 7, 69], ⟨13, true, (375511/1000000)⟩⟩, ⟨.polynomial 37, [86, 7, 69], ⟨37, true, (81681/250000)⟩⟩, ⟨.polynomial 38, [87, 7, 68], ⟨39, true, (369907/1000000)⟩⟩, ⟨.polynomial 39, [25, 83, 18], ⟨48, true, (37971/100000)⟩⟩, ⟨.polynomial 40, [86, 6, 62], ⟨15, true, (89897/250000)⟩⟩, ⟨.polynomial 42, [12, 85, 29], ⟨18, true, (413619/1000000)⟩⟩, ⟨.polynomial 43, [86, 11, 19], ⟨89, true, (210241/500000)⟩⟩, ⟨.polynomial 44, [16, 30, 32], ⟨235, true, (397013/1000000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (397013/1000000)⟩, ⟨89, true, (210241/500000)⟩, ⟨18, true, (413619/1000000)⟩, ⟨15, true, (89897/250000)⟩, ⟨48, true, (37971/100000)⟩, ⟨39, true, (369907/1000000)⟩, ⟨37, true, (81681/250000)⟩, ⟨13, true, (375511/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [17, 36, 77], ⟨123, true, (189621/500000)⟩⟩, ⟨.polynomial 58, [18, 36, 75], ⟨239, true, (371801/1000000)⟩⟩, ⟨.polynomial 46, [86, 84, 25], ⟨248, true, (334007/1000000)⟩⟩, ⟨.polynomial 48, [49, 12, 69], ⟨125, true, (182899/500000)⟩⟩, ⟨.polynomial 59, [22, 42, 72], ⟨134, true, (224119/500000)⟩⟩, ⟨.polynomial 1, [23, 78, 72], ⟨349, true, (99491/250000)⟩⟩, ⟨.polynomial 49, [74, 25, 17], ⟨146, true, (389943/1000000)⟩⟩, ⟨.polynomial 51, [73, 31, 18], ⟨156, true, (65667/200000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (65667/200000)⟩, ⟨146, true, (389943/1000000)⟩, ⟨349, true, (99491/250000)⟩, ⟨134, true, (224119/500000)⟩, ⟨125, true, (182899/500000)⟩, ⟨248, true, (334007/1000000)⟩, ⟨239, true, (371801/1000000)⟩, ⟨123, true, (189621/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 60, [95, 2, 6, 88, 62], ⟨389, true, (27117/250000)⟩⟩, ⟨.polynomial 53, [88, 84, 87, 86, 21], ⟨138, true, (121547/1000000)⟩⟩, ⟨.polynomial 4, [17, 75, 99, 89, 67], ⟨139, true, (2551/20000)⟩⟩, ⟨.polynomial 5, [75, 105, 84, 14, 0, 101, 67], ⟨137, true, (143279/1000000)⟩⟩, ⟨.polynomial 61, [93, 22, 84, 18, 7, 102, 62], ⟨47, true, (59029/500000)⟩⟩, ⟨.polynomial 6, [98, 101, 6, 109, 97, 15, 71], ⟨126, true, (157899/1000000)⟩⟩, ⟨.polynomial 7, [9, 102, 7, 106, 91, 18, 69], ⟨346, true, (150419/1000000)⟩⟩, ⟨.polynomial 55, [94, 103, 7, 107, 92, 41, 70], ⟨356, true, (10511/62500)⟩⟩]
def state63 : List Endpoint := [⟨356, true, (10511/62500)⟩, ⟨346, true, (150419/1000000)⟩, ⟨126, true, (157899/1000000)⟩, ⟨47, true, (59029/500000)⟩, ⟨137, true, (143279/1000000)⟩, ⟨139, true, (2551/20000)⟩, ⟨138, true, (121547/1000000)⟩, ⟨389, true, (27117/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨356, true, (10511/62500)⟩, ⟨346, true, (150419/1000000)⟩, ⟨126, true, (157899/1000000)⟩, ⟨47, true, (59029/500000)⟩, ⟨137, true, (143279/1000000)⟩, ⟨139, true, (2551/20000)⟩, ⟨138, true, (121547/1000000)⟩, ⟨389, true, (27117/250000)⟩, ⟨146, true, (389943/1000000)⟩, ⟨349, true, (99491/250000)⟩, ⟨134, true, (224119/500000)⟩, ⟨125, true, (182899/500000)⟩, ⟨248, true, (334007/1000000)⟩, ⟨123, true, (189621/500000)⟩, ⟨235, true, (397013/1000000)⟩, ⟨89, true, (210241/500000)⟩, ⟨15, true, (89897/250000)⟩, ⟨39, true, (369907/1000000)⟩, ⟨37, true, (81681/250000)⟩, ⟨13, true, (375511/1000000)⟩, ⟨27, true, (107929/1000000)⟩, ⟨17, true, (43397/250000)⟩, ⟨16, true, (189511/1000000)⟩, ⟨236, true, (4011/31250)⟩, ⟨579, true, (31767/250000)⟩, ⟨468, true, (148007/1000000)⟩, ⟨257, true, (19561/200000)⟩, ⟨56, true, (111917/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 26, 31, 33, 36, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 10, [57, 12, 55, 65, 6, 64, 34], ⟨168, true, (131111/1000000)⟩⟩, ⟨.polynomial 11, [62, 78, 72, 24, 75, 65, 43], ⟨256, true, (12561/125000)⟩⟩, ⟨.polynomial 13, [81, 59, 66, 21, 79, 12, 34], ⟨46, true, (27743/200000)⟩⟩, ⟨.polynomial 19, [77, 51, 73, 13, 21, 55, 42], ⟨357, true, (174369/1000000)⟩⟩, ⟨.polynomial 22, [78, 48, 20, 57, 23, 28, 34], ⟨79, true, (148793/1000000)⟩⟩, ⟨.polynomial 56, [19, 49, 16, 58, 18, 29, 35], ⟨279, true, (135917/1000000)⟩⟩, ⟨.polynomial 23, [79, 3, 7], ⟨34, true, (191067/500000)⟩⟩, ⟨.polynomial 26, [10, 28, 55], ⟨14, true, (192323/500000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (192323/500000)⟩, ⟨34, true, (191067/500000)⟩, ⟨279, true, (135917/1000000)⟩, ⟨79, true, (148793/1000000)⟩, ⟨357, true, (174369/1000000)⟩, ⟨46, true, (27743/200000)⟩, ⟨256, true, (12561/125000)⟩, ⟨168, true, (131111/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 27, [5, 76, 33], ⟨48, true, (189861/500000)⟩⟩, ⟨.polynomial 28, [12, 4, 56], ⟨49, true, (359851/1000000)⟩⟩, ⟨.polynomial 30, [80, 5, 34], ⟨59, true, (368861/1000000)⟩⟩, ⟨.polynomial 31, [34, 13, 68], ⟨123, true, (379251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 13, 9, 85, 82, 8, 63], ⟨567, true, (106659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 13, 40, 86, 4, 73, 63], ⟨468, true, (74007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 14, 41, 87, 83, 19, 59], ⟨169, true, (101823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 72, 37, 88, 10, 68, 59], ⟨679, true, (100861/1000000)⟩⟩]
def state65 : List Endpoint := [⟨679, true, (100861/1000000)⟩, ⟨169, true, (101823/1000000)⟩, ⟨468, true, (74007/500000)⟩, ⟨567, true, (106659/1000000)⟩, ⟨123, true, (379251/1000000)⟩, ⟨59, true, (368861/1000000)⟩, ⟨49, true, (359851/1000000)⟩, ⟨48, true, (189861/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [56, 73, 38, 89, 31, 23, 59], ⟨689, true, (143587/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 65, 38, 20, 6, 66, 62], ⟨579, true, (127071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 64, 39, 88, 97, 84, 83], ⟨247, true, (206741/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 65, 40, 89, 16, 47, 27], ⟨467, true, (168269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [56, 2, 15, 90, 13, 81, 29], ⟨347, true, (8479/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 20, 89, 43, 101, 9, 88], ⟨236, true, (64177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 23, 86, 0, 100, 41, 14], ⟨16, true, (189527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 24, 87, 1, 43, 41, 26], ⟨67, true, (140729/1000000)⟩⟩]
def state66 : List Endpoint := [⟨67, true, (140729/1000000)⟩, ⟨16, true, (189527/1000000)⟩, ⟨236, true, (64177/500000)⟩, ⟨347, true, (8479/40000)⟩, ⟨467, true, (168269/1000000)⟩, ⟨247, true, (206741/1000000)⟩, ⟨579, true, (127071/1000000)⟩, ⟨689, true, (143587/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨67, true, (140729/1000000)⟩, ⟨16, true, (189527/1000000)⟩, ⟨236, true, (64177/500000)⟩, ⟨347, true, (8479/40000)⟩, ⟨467, true, (168269/1000000)⟩, ⟨247, true, (206741/1000000)⟩, ⟨579, true, (127071/1000000)⟩, ⟨689, true, (143587/1000000)⟩, ⟨679, true, (100861/1000000)⟩, ⟨169, true, (101823/1000000)⟩, ⟨468, true, (74007/500000)⟩, ⟨567, true, (106659/1000000)⟩, ⟨123, true, (379251/1000000)⟩, ⟨49, true, (359851/1000000)⟩, ⟨279, true, (135917/1000000)⟩, ⟨357, true, (174369/1000000)⟩, ⟨46, true, (27743/200000)⟩, ⟨256, true, (12561/125000)⟩, ⟨168, true, (131111/1000000)⟩, ⟨356, true, (10511/62500)⟩, ⟨346, true, (150419/1000000)⟩, ⟨126, true, (157899/1000000)⟩, ⟨137, true, (143279/1000000)⟩, ⟨146, true, (389943/1000000)⟩, ⟨125, true, (182899/500000)⟩, ⟨15, true, (89897/250000)⟩, ⟨39, true, (369907/1000000)⟩, ⟨13, true, (375511/1000000)⟩, ⟨257, true, (19561/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 20, 21, 22, 23, 24, 25, 26, 28, 32, 35, 40, 41, 43, 50, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [34, 20, 58, 2, 67, 26, 13], ⟨69, true, (45979/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [35, 21, 59, 3, 34, 56], ⟨356, false, (59553/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 45, 49, 5, 53, 25, 11], ⟨167, true, (128683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 9, 50, 18, 30, 28, 65], ⟨17, true, (173601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [33, 10, 51, 19, 16, 28, 61], ⟨127, true, (174999/1000000)⟩⟩, ⟨.polynomial 36, [70, 6, 56], ⟨13, true, (375527/1000000)⟩⟩, ⟨.polynomial 37, [71, 6, 56], ⟨37, true, (326729/1000000)⟩⟩, ⟨.polynomial 39, [23, 68, 17], ⟨48, true, (379729/1000000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (379729/1000000)⟩, ⟨37, true, (326729/1000000)⟩, ⟨13, true, (375527/1000000)⟩, ⟨127, true, (174999/1000000)⟩, ⟨17, true, (173601/1000000)⟩, ⟨167, true, (128683/1000000)⟩, ⟨356, false, (59553/125000)⟩, ⟨69, true, (45979/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 40, [71, 4, 50], ⟨15, true, (359601/1000000)⟩⟩, ⟨.polynomial 42, [10, 70, 27], ⟨18, true, (206819/500000)⟩⟩, ⟨.polynomial 43, [71, 9, 17], ⟨89, true, (420503/1000000)⟩⟩, ⟨.polynomial 44, [13, 28, 30], ⟨235, true, (198509/500000)⟩⟩, ⟨.polynomial 45, [14, 33, 63], ⟨123, true, (379253/1000000)⟩⟩, ⟨.polynomial 46, [71, 69, 23], ⟨248, true, (167007/500000)⟩⟩, ⟨.polynomial 47, [19, 28, 57], ⟨249, true, (217829/500000)⟩⟩, ⟨.polynomial 48, [43, 10, 57], ⟨125, true, (91451/250000)⟩⟩]
def state68 : List Endpoint := [⟨125, true, (91451/250000)⟩, ⟨249, true, (217829/500000)⟩, ⟨248, true, (167007/500000)⟩, ⟨123, true, (379253/1000000)⟩, ⟨235, true, (198509/500000)⟩, ⟨89, true, (420503/1000000)⟩, ⟨18, true, (206819/500000)⟩, ⟨15, true, (359601/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [19, 38, 60], ⟨134, true, (224127/500000)⟩⟩, ⟨.polynomial 49, [61, 21, 14], ⟨146, true, (6093/15625)⟩⟩, ⟨.polynomial 50, [22, 61, 26], ⟨469, true, (36213/100000)⟩⟩, ⟨.polynomial 62, [30, 25, 27], ⟨569, true, (334591/1000000)⟩⟩, ⟨.polynomial 53, [73, 69, 72, 71, 18], ⟨138, true, (30387/250000)⟩⟩, ⟨.polynomial 61, [76, 17, 67, 14, 4, 84, 51], ⟨47, true, (59031/500000)⟩⟩, ⟨.polynomial 6, [81, 83, 4, 90, 80, 12, 59], ⟨126, true, (157903/1000000)⟩⟩, ⟨.polynomial 54, [81, 12, 4, 91, 8, 84, 60], ⟨269, true, (37617/250000)⟩⟩]
def state69 : List Endpoint := [⟨269, true, (37617/250000)⟩, ⟨126, true, (157903/1000000)⟩, ⟨47, true, (59031/500000)⟩, ⟨138, true, (30387/250000)⟩, ⟨569, true, (334591/1000000)⟩, ⟨469, true, (36213/100000)⟩, ⟨146, true, (6093/15625)⟩, ⟨134, true, (224127/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨269, true, (37617/250000)⟩, ⟨126, true, (157903/1000000)⟩, ⟨47, true, (59031/500000)⟩, ⟨138, true, (30387/250000)⟩, ⟨569, true, (334591/1000000)⟩, ⟨146, true, (6093/15625)⟩, ⟨134, true, (224127/500000)⟩, ⟨125, true, (91451/250000)⟩, ⟨248, true, (167007/500000)⟩, ⟨123, true, (379253/1000000)⟩, ⟨235, true, (198509/500000)⟩, ⟨15, true, (359601/1000000)⟩, ⟨48, true, (379729/1000000)⟩, ⟨37, true, (326729/1000000)⟩, ⟨13, true, (375527/1000000)⟩, ⟨17, true, (173601/1000000)⟩, ⟨16, true, (189527/1000000)⟩, ⟨236, true, (64177/500000)⟩, ⟨579, true, (127071/1000000)⟩, ⟨468, true, (74007/500000)⟩, ⟨256, true, (12561/125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 20, 25, 26, 30, 34, 41, 53, 54, 56, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 7, [6, 43, 5, 46, 38, 12, 25], ⟨346, true, (18803/125000)⟩⟩, ⟨.polynomial 10, [39, 9, 38, 42, 4, 41, 25], ⟨168, true, (16389/125000)⟩⟩, ⟨.polynomial 13, [52, 40, 42, 16, 51, 8, 25], ⟨46, true, (867/6250)⟩⟩, ⟨.polynomial 19, [51, 35, 48, 9, 16, 37, 30], ⟨357, true, (174371/1000000)⟩⟩, ⟨.polynomial 22, [52, 33, 15, 39, 18, 22, 26], ⟨79, true, (74399/500000)⟩⟩, ⟨.polynomial 56, [15, 34, 12, 40, 14, 23, 27], ⟨279, true, (135921/1000000)⟩⟩, ⟨.polynomial 27, [3, 49, 25], ⟨48, true, (189867/500000)⟩⟩, ⟨.polynomial 30, [52, 2, 25], ⟨59, true, (368869/1000000)⟩⟩]
def state70 : List Endpoint := [⟨59, true, (368869/1000000)⟩, ⟨48, true, (189867/500000)⟩, ⟨279, true, (135921/1000000)⟩, ⟨79, true, (74399/500000)⟩, ⟨357, true, (174371/1000000)⟩, ⟨46, true, (867/6250)⟩, ⟨168, true, (16389/125000)⟩, ⟨346, true, (18803/125000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 63, [25, 48, 7], ⟨234, true, (185889/500000)⟩⟩, ⟨.polynomial 31, [26, 10, 47], ⟨123, true, (379257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [38, 48, 26, 57, 5, 45, 39], ⟨679, true, (50431/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 43, 26, 13, 3, 44, 41], ⟨579, true, (3971/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 43, 27, 57, 61, 32, 13], ⟨267, true, (20823/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 11, 56, 29, 64, 3, 55], ⟨236, true, (25671/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 2, 49, 10, 28, 25, 58], ⟨17, true, (34721/200000)⟩⟩]
def state71 : List Endpoint := [⟨17, true, (34721/200000)⟩, ⟨236, true, (25671/200000)⟩, ⟨267, true, (20823/200000)⟩, ⟨579, true, (3971/31250)⟩, ⟨679, true, (50431/500000)⟩, ⟨123, true, (379257/1000000)⟩, ⟨234, true, (185889/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-375527/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-189867/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-368869/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-185889/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-379257/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-167007/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25671/200000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-37617/250000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-34721/200000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-135921/1000000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-20823/200000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-334591/1000000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-50431/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (375527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((375527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (189867/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((189867/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (368869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((368869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (185889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((185889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (379257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((379257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (167007/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((167007/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (25671/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25671/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨269, true, (37617/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((37617/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (34721/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((34721/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (135921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((135921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (20823/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((20823/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨569, true, (334591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((334591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (50431/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((50431/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((61639/200000),(110777/200000)), ((107561/200000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(417147/1000000)), ((101431/125000),1)]

def box0 : Box := [((31/251),(112013/250000)), ((31/251),(45233/100000)), ((54767/100000),(220/251)), ((503239/1000000),(220/251)), ((544351/1000000),(220/251)), ((137987/250000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((702049/1000000),1), ((31/251),(496761/1000000)), ((31/251),(455649/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(112013/250000)⟩, ⟨0,5,true,(137987/250000)⟩, ⟨1,3,true,(503239/1000000)⟩, ⟨1,11,false,(496761/1000000)⟩, ⟨2,4,true,(544351/1000000)⟩, ⟨2,12,false,(455649/1000000)⟩, ⟨3,1,false,(45233/100000)⟩, ⟨3,2,true,(54767/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(112013/250000)), ((31/251),(443797/1000000)), ((556203/1000000),(220/251)), ((100917/200000),(220/251)), ((544351/1000000),(220/251)), ((137987/250000),(220/251)), ((255929/1000000),(59993/100000)), ((8523/50000),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((362421/500000),1), ((31/251),(99083/200000)), ((31/251),(455649/1000000)), ((721187/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(443797/1000000)⟩, ⟨4,2,true,(556203/1000000)⟩, ⟨5,3,true,(100917/200000)⟩, ⟨5,11,false,(99083/200000)⟩, ⟨6,10,true,(362421/500000)⟩, ⟨7,13,true,(721187/1000000)⟩, ⟨8,7,true,(8523/50000)⟩, ⟨9,6,false,(59993/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(112013/250000)), ((31/251),(327779/1000000)), ((556203/1000000),(220/251)), ((148379/250000),(220/251)), ((544351/1000000),(220/251)), ((137987/250000),(220/251)), ((142981/500000),(59993/100000)), ((43301/200000),(514461/1000000)), ((129713/500000),(110777/200000)), ((122259/250000),(156699/200000)), ((362421/500000),1), ((31/251),(99083/200000)), ((31/251),(455649/1000000)), ((721187/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(273973/1000000)⟩, ⟨11,8,true,(115277/500000)⟩, ⟨12,8,true,(129713/500000)⟩, ⟨13,6,true,(142981/500000)⟩, ⟨14,9,true,(122259/250000)⟩, ⟨15,7,true,(43301/200000)⟩, ⟨16,1,false,(327779/1000000)⟩, ⟨16,3,true,(148379/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(112013/250000)), ((31/251),(327779/1000000)), ((164581/250000),(220/251)), ((148379/250000),(220/251)), ((148379/250000),(220/251)), ((148379/250000),(220/251)), ((89223/200000),(59993/100000)), ((43301/200000),(4629/12500)), ((129713/500000),(110777/200000)), ((122259/250000),(156699/200000)), ((812573/1000000),1), ((31/251),(99083/200000)), ((31/251),(455649/1000000)), ((756897/1000000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(89223/200000)⟩, ⟨16,7,false,(4629/12500)⟩, ⟨17,2,true,(562179/1000000)⟩, ⟨18,5,true,(148379/250000)⟩, ⟨19,2,true,(164581/250000)⟩, ⟨20,4,true,(148379/250000)⟩, ⟨6,10,true,(812573/1000000)⟩, ⟨7,13,true,(756897/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(112013/250000)), ((31/251),(327779/1000000)), ((733371/1000000),(220/251)), ((148379/250000),(220/251)), ((148379/250000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((36121/125000),(110777/200000)), ((259289/500000),(156699/200000)), ((812573/1000000),1), ((31/251),(99083/200000)), ((31/251),(417147/1000000)), ((756897/1000000),1)]
def cutGroup4 : List Cut := [⟨21,12,false,(89889/200000)⟩, ⟨9,2,true,(733371/1000000)⟩, ⟨9,5,true,(328507/500000)⟩, ⟨9,6,false,(110777/200000)⟩, ⟨9,7,false,(12971/40000)⟩, ⟨22,8,true,(36121/125000)⟩, ⟨22,12,false,(417147/1000000)⟩, ⟨14,9,true,(259289/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(197321/500000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((61639/200000),(110777/200000)), ((259289/500000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(417147/1000000)), ((101431/125000),1)]
def cutGroup5 : List Cut := [⟨15,0,false,(197321/500000)⟩, ⟨15,11,false,(365079/1000000)⟩, ⟨16,1,false,(266629/1000000)⟩, ⟨16,3,true,(328507/500000)⟩, ⟨20,4,true,(328507/500000)⟩, ⟨6,10,true,(175409/200000)⟩, ⟨7,13,true,(101431/125000)⟩, ⟨22,8,true,(61639/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨14,9,true,(107561/200000)⟩, ⟨15,0,false,(380603/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-232587329527/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14265764727/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((3177265894731/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3707539/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-170703853269/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-151167829831/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27926705457/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-262833248277/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14139572433/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨69, true, (1999599148437/10040000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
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
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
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
    cap_seed hs (2,1,6) false (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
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
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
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
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (261319224149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-261319224149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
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
    floor_seed hs (2,1,6) false (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (553438527201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553438527201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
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
    floor_seed hs (0,2,4) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 57, 39], ⟨13, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [67, 54, 37], ⟨39, true, (385163/1000000)⟩⟩, ⟨.polynomial 2, [59, 56, 25], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [54, 49, 42], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [71, 58, 68, 64, 18], ⟨36, true, (50653/500000)⟩⟩, ⟨.polynomial 5, [49, 42, 46, 44, 10], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 6, [5, 31, 62, 46, 21], ⟨139, true, (27499/200000)⟩⟩, ⟨.polynomial 7, [46, 65, 44, 68, 1, 67, 27], ⟨168, true, (129337/1000000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (129337/1000000)⟩, ⟨139, true, (27499/200000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨36, true, (50653/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨39, true, (385163/1000000)⟩, ⟨13, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 75, 43, 69, 1, 67, 21], ⟨137, true, (78967/500000)⟩⟩, ⟨.polynomial 9, [57, 63, 40, 77, 56, 6, 16], ⟨48, true, (60349/200000)⟩⟩, ⟨.polynomial 10, [50, 64, 37, 74, 49, 68, 21], ⟨356, true, (1633/8000)⟩⟩, ⟨.polynomial 10, [51, 65, 38, 75, 50, 69, 13], ⟨18, true, (71427/200000)⟩⟩, ⟨.polynomial 11, [4, 85, 66, 60, 0, 59, 20], ⟨16, true, (9001/50000)⟩⟩, ⟨.polynomial 11, [5, 86, 67, 61, 1, 60, 25], ⟨248, true, (284873/1000000)⟩⟩, ⟨.polynomial 12, [53, 0, 51, 62, 8, 61, 24], ⟨168, true, (156277/1000000)⟩⟩, ⟨.polynomial 13, [88, 54, 62, 14, 85, 59, 24], ⟨46, true, (81427/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨248, true, (284873/1000000)⟩, ⟨16, true, (9001/50000)⟩, ⟨18, true, (71427/200000)⟩, ⟨356, true, (1633/8000)⟩, ⟨48, true, (60349/200000)⟩, ⟨137, true, (78967/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [79, 7, 49, 15, 75, 60, 19], ⟨47, true, (135821/1000000)⟩⟩, ⟨.polynomial 15, [1, 11, 71, 61, 7, 56, 36], ⟨468, true, (88173/500000)⟩⟩, ⟨.polynomial 16, [78, 12, 72, 58, 76, 57, 37], ⟨568, true, (5659/25000)⟩⟩, ⟨.polynomial 17, [81, 54, 49, 17, 2, 12, 23], ⟨17, true, (20081/200000)⟩⟩, ⟨.polynomial 18, [92, 50, 79, 68, 89, 54, 37], ⟨257, true, (7487/62500)⟩⟩, ⟨.polynomial 19, [88, 51, 80, 65, 86, 55, 38], ⟨357, true, (26737/125000)⟩⟩, ⟨.polynomial 20, [96, 3, 74, 76, 94, 59, 42], ⟨268, true, (93637/1000000)⟩⟩, ⟨.polynomial 21, [18, 10, 62], ⟨13, true, (187163/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (187163/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩, ⟨17, true, (20081/200000)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨47, true, (135821/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [19, 79, 62], ⟨37, true, (143653/500000)⟩⟩, ⟨.polynomial 23, [8, 5, 55], ⟨14, true, (164613/500000)⟩⟩, ⟨.polynomial 24, [10, 80, 8], ⟨48, true, (2161/5000)⟩⟩, ⟨.polynomial 25, [86, 7, 53], ⟨15, true, (57281/200000)⟩⟩, ⟨.polynomial 26, [75, 5, 10], ⟨248, true, (362983/1000000)⟩⟩, ⟨.polynomial 27, [7, 64, 53], ⟨359, true, (49987/125000)⟩⟩, ⟨.polynomial 28, [6, 48], ⟨17, true, (17203/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 20, 91, 26, 87, 24, 56], ⟨169, true, (25979/250000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (25979/250000)⟩, ⟨17, true, (17203/125000)⟩, ⟨359, true, (49987/125000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨15, true, (57281/200000)⟩, ⟨48, true, (2161/5000)⟩, ⟨14, true, (164613/500000)⟩, ⟨37, true, (143653/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 71, 19, 27, 95, 77, 66], ⟨456, true, (16517/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 59, 2, 92, 17, 0, 64], ⟨467, true, (164731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 15, 88, 94, 108, 86, 84], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 78, 82, 0, 107, 102, 98], ⟨56, true, (259199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 79, 83, 1, 107, 12, 10], ⟨16, true, (90061/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 80, 84, 2, 106, 12, 20], ⟨67, true, (64493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [48, 81, 85, 3, 34, 86], ⟨126, true, (23019/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 82, 86, 4, 18, 17, 72], ⟨567, true, (58583/500000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (58583/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩, ⟨16, true, (90061/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨456, true, (16517/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (58583/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩, ⟨16, true, (90061/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨169, true, (25979/250000)⟩, ⟨359, true, (49987/125000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨15, true, (57281/200000)⟩, ⟨48, true, (2161/5000)⟩, ⟨13, true, (187163/500000)⟩, ⟨357, true, (26737/125000)⟩, ⟨568, true, (5659/25000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨137, true, (78967/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨36, true, (50653/500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 16, 18, 21, 25, 31, 34, 35, 40, 41, 43, 44, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 82, 84, 85, 87, 88, 89, 90, 94, 96, 99, 103, 104, 107, 108, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [25, 49, 1, 5, 56, 53, 45], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [24, 43, 17, 52, 9, 44, 38], ⟨579, true, (125563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [22, 0, 48, 15, 14, 12, 61], ⟨17, true, (163799/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [23, 1, 49, 16, 52, 42, 10], ⟨167, true, (130513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [23, 0, 4, 42, 71, 70, 69], ⟨27, true, (1757/15625)⟩⟩, ⟨.polynomial 0, [23, 8, 54], ⟨13, true, (93607/250000)⟩⟩, ⟨.polynomial 29, [24, 8, 54], ⟨37, true, (80823/250000)⟩⟩, ⟨.polynomial 30, [67, 4, 45], ⟨15, true, (349799/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (349799/1000000)⟩, ⟨37, true, (80823/250000)⟩, ⟨13, true, (93607/250000)⟩, ⟨27, true, (1757/15625)⟩, ⟨167, true, (130513/1000000)⟩, ⟨17, true, (163799/1000000)⟩, ⟨579, true, (125563/1000000)⟩, ⟨456, true, (134119/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [12, 66, 22], ⟨58, true, (578559/1000000)⟩⟩, ⟨.polynomial 2, [12, 67, 24], ⟨18, true, (429399/1000000)⟩⟩, ⟨.polynomial 3, [15, 11, 59], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 32, [53, 17, 7], ⟨146, true, (97061/250000)⟩⟩, ⟨.polynomial 4, [75, 70, 74, 16, 41], ⟨36, true, (106763/1000000)⟩⟩, ⟨.polynomial 6, [7, 50, 72, 63, 43], ⟨139, true, (14667/100000)⟩⟩, ⟨.polynomial 8, [50, 77, 60, 6, 0, 74, 42], ⟨137, true, (169203/1000000)⟩⟩, ⟨.polynomial 33, [67, 73, 3, 77, 64, 26, 42], ⟨346, true, (190377/1000000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (190377/1000000)⟩, ⟨137, true, (169203/1000000)⟩, ⟨139, true, (14667/100000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨146, true, (97061/250000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨18, true, (429399/1000000)⟩, ⟨58, true, (578559/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [66, 74, 55, 78, 65, 7, 43], ⟨356, true, (207227/1000000)⟩⟩, ⟨.polynomial 11, [32, 85, 75, 72, 7, 71, 41], ⟨16, true, (98967/500000)⟩⟩, ⟨.polynomial 12, [67, 27, 65, 73, 35, 72, 44], ⟨168, true, (167283/1000000)⟩⟩, ⟨.polynomial 13, [87, 68, 73, 13, 84, 71, 44], ⟨46, true, (17203/100000)⟩⟩, ⟨.polynomial 34, [85, 37, 78, 9, 84, 69, 53], ⟨268, true, (24141/250000)⟩⟩, ⟨.polynomial 14, [82, 6, 65, 15, 81, 73, 42], ⟨47, true, (72553/500000)⟩⟩, ⟨.polynomial 15, [2, 39, 80, 74, 33, 71, 55], ⟨468, true, (197053/1000000)⟩⟩, ⟨.polynomial 16, [27, 40, 81, 73, 14, 72, 56], ⟨568, true, (241083/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (241083/1000000)⟩, ⟨468, true, (197053/1000000)⟩, ⟨47, true, (72553/500000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (17203/100000)⟩, ⟨168, true, (167283/1000000)⟩, ⟨16, true, (98967/500000)⟩, ⟨356, true, (207227/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [87, 66, 84, 76, 17, 69, 56], ⟨357, true, (5529/25000)⟩⟩, ⟨.polynomial 35, [88, 61, 17, 71, 19, 23, 46], ⟨79, true, (41371/250000)⟩⟩, ⟨.polynomial 21, [13, 8, 75], ⟨13, true, (397697/1000000)⟩⟩, ⟨.polynomial 22, [14, 29, 75], ⟨37, true, (328749/1000000)⟩⟩, ⟨.polynomial 23, [6, 25, 70], ⟨14, true, (80381/200000)⟩⟩, ⟨.polynomial 24, [9, 87, 6], ⟨48, true, (462083/1000000)⟩⟩, ⟨.polynomial 36, [35, 84, 14], ⟨234, true, (13001/31250)⟩⟩, ⟨.polynomial 26, [85, 10, 8], ⟨248, true, (386617/1000000)⟩⟩]
def state8 : List Endpoint := [⟨248, true, (386617/1000000)⟩, ⟨234, true, (13001/31250)⟩, ⟨48, true, (462083/1000000)⟩, ⟨14, true, (80381/200000)⟩, ⟨37, true, (328749/1000000)⟩, ⟨13, true, (397697/1000000)⟩, ⟨79, true, (41371/250000)⟩, ⟨357, true, (5529/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 27, [7, 78, 30], ⟨359, true, (439723/1000000)⟩⟩, ⟨.polynomial 37, [2], ⟨123, true, (13001/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 18, 14, 21, 94, 9, 78], ⟨567, true, (120043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 39, 22, 94, 21, 72], ⟨169, true, (108871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 13, 94, 16, 105, 5, 93], ⟨236, true, (132897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 75, 34, 97, 17, 36, 25], ⟨467, true, (17527/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 22, 92, 1, 105, 101, 99], ⟨56, true, (259303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 23, 93, 2, 105, 12, 10], ⟨16, true, (198137/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (198137/1000000)⟩, ⟨56, true, (259303/1000000)⟩, ⟨467, true, (17527/100000)⟩, ⟨236, true, (132897/1000000)⟩, ⟨169, true, (108871/1000000)⟩, ⟨567, true, (120043/1000000)⟩, ⟨123, true, (13001/31250)⟩, ⟨359, true, (439723/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (198137/1000000)⟩, ⟨56, true, (259303/1000000)⟩, ⟨467, true, (17527/100000)⟩, ⟨236, true, (132897/1000000)⟩, ⟨169, true, (108871/1000000)⟩, ⟨567, true, (120043/1000000)⟩, ⟨123, true, (13001/31250)⟩, ⟨359, true, (439723/1000000)⟩, ⟨248, true, (386617/1000000)⟩, ⟨48, true, (462083/1000000)⟩, ⟨37, true, (328749/1000000)⟩, ⟨13, true, (397697/1000000)⟩, ⟨79, true, (41371/250000)⟩, ⟨357, true, (5529/25000)⟩, ⟨568, true, (241083/1000000)⟩, ⟨47, true, (72553/500000)⟩, ⟨168, true, (167283/1000000)⟩, ⟨346, true, (190377/1000000)⟩, ⟨137, true, (169203/1000000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨146, true, (97061/250000)⟩, ⟨15, true, (349799/1000000)⟩, ⟨27, true, (1757/15625)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 21, 24, 25, 27, 28, 32, 35, 39, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 17, 58, 3, 22, 10, 15], ⟨67, true, (149503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [33, 18, 59, 4, 7, 60], ⟨126, true, (190921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [31, 49, 20, 58, 57, 52], ⟨157, true, (18911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [32, 50, 21, 59, 10, 51, 46], ⟨579, true, (32447/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 49, 55, 60, 58, 24, 8], ⟨167, true, (4139/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 1, 56, 18, 16, 26, 67], ⟨17, true, (35447/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [31, 1, 11, 3, 76, 75, 74], ⟨27, true, (112737/1000000)⟩⟩, ⟨.polynomial 0, [26, 7, 61], ⟨13, true, (3979/10000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (3979/10000)⟩, ⟨27, true, (112737/1000000)⟩, ⟨17, true, (35447/200000)⟩, ⟨167, true, (4139/31250)⟩, ⟨579, true, (32447/250000)⟩, ⟨157, true, (18911/200000)⟩, ⟨126, true, (190921/1000000)⟩, ⟨67, true, (149503/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [27, 7, 61], ⟨37, true, (174633/500000)⟩⟩, ⟨.polynomial 30, [72, 3, 6], ⟨15, true, (36479/100000)⟩⟩, ⟨.polynomial 31, [11, 71, 24], ⟨58, true, (296693/500000)⟩⟩, ⟨.polynomial 38, [74, 23, 7], ⟨59, true, (24267/62500)⟩⟩, ⟨.polynomial 2, [12, 73, 28], ⟨18, true, (22921/50000)⟩⟩, ⟨.polynomial 3, [16, 11, 67], ⟨123, true, (208409/500000)⟩⟩, ⟨.polynomial 32, [61, 16, 9], ⟨146, true, (200359/500000)⟩⟩, ⟨.polynomial 4, [81, 76, 80, 16, 50], ⟨36, true, (13347/125000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (13347/125000)⟩, ⟨146, true, (200359/500000)⟩, ⟨123, true, (208409/500000)⟩, ⟨18, true, (22921/50000)⟩, ⟨59, true, (24267/62500)⟩, ⟨58, true, (296693/500000)⟩, ⟨15, true, (36479/100000)⟩, ⟨37, true, (174633/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [8, 59, 78, 71, 52], ⟨139, true, (74989/500000)⟩⟩, ⟨.polynomial 8, [59, 83, 68, 7, 0, 80, 51], ⟨137, true, (171781/1000000)⟩⟩, ⟨.polynomial 39, [65, 6, 60, 82, 64, 81, 54], ⟨479, true, (1877/20000)⟩⟩, ⟨.polynomial 9, [78, 80, 4, 86, 77, 6, 56], ⟨126, true, (195409/1000000)⟩⟩, ⟨.polynomial 33, [77, 81, 5, 85, 74, 29, 53], ⟨346, true, (97931/500000)⟩⟩, ⟨.polynomial 10, [76, 82, 65, 86, 75, 10, 54], ⟨356, true, (104529/500000)⟩⟩, ⟨.polynomial 11, [38, 93, 83, 81, 9, 80, 52], ⟨16, true, (102591/500000)⟩⟩, ⟨.polynomial 12, [77, 31, 75, 82, 47, 81, 55], ⟨168, true, (85307/500000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (85307/500000)⟩, ⟨16, true, (102591/500000)⟩, ⟨356, true, (104529/500000)⟩, ⟨346, true, (97931/500000)⟩, ⟨126, true, (195409/1000000)⟩, ⟨479, true, (1877/20000)⟩, ⟨137, true, (171781/1000000)⟩, ⟨139, true, (74989/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [95, 78, 82, 16, 92, 81, 55], ⟨46, true, (175337/1000000)⟩⟩, ⟨.polynomial 34, [93, 49, 86, 11, 92, 79, 64], ⟨268, true, (6097/62500)⟩⟩, ⟨.polynomial 14, [90, 8, 75, 18, 89, 83, 53], ⟨47, true, (148139/1000000)⟩⟩, ⟨.polynomial 15, [2, 51, 88, 84, 36, 81, 66], ⟨468, true, (202101/1000000)⟩⟩, ⟨.polynomial 16, [29, 52, 89, 83, 17, 82, 67], ⟨568, true, (243199/1000000)⟩⟩, ⟨.polynomial 19, [95, 76, 92, 86, 20, 79, 67], ⟨357, true, (225421/1000000)⟩⟩, ⟨.polynomial 35, [96, 72, 20, 81, 22, 26, 57], ⟨79, true, (34471/200000)⟩⟩, ⟨.polynomial 21, [15, 8, 85], ⟨13, true, (202479/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (202479/500000)⟩, ⟨79, true, (34471/200000)⟩, ⟨357, true, (225421/1000000)⟩, ⟨568, true, (243199/1000000)⟩, ⟨468, true, (202101/1000000)⟩, ⟨47, true, (148139/1000000)⟩, ⟨268, true, (6097/62500)⟩, ⟨46, true, (175337/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [16, 31, 85], ⟨37, true, (349279/1000000)⟩⟩, ⟨.polynomial 24, [8, 94, 5], ⟨48, true, (235219/500000)⟩⟩, ⟨.polynomial 40, [11, 95, 10], ⟨18, true, (117199/250000)⟩⟩, ⟨.polynomial 36, [38, 93, 14], ⟨234, true, (421759/1000000)⟩⟩, ⟨.polynomial 26, [94, 10, 8], ⟨248, true, (392653/1000000)⟩⟩, ⟨.polynomial 27, [7, 88, 33], ⟨359, true, (448209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 17, 13, 22, 101, 8, 87], ⟨567, true, (3037/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 17, 40, 23, 101, 22, 82], ⟨169, true, (3433/31250)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (3433/31250)⟩, ⟨567, true, (3037/25000)⟩, ⟨359, true, (448209/1000000)⟩, ⟨248, true, (392653/1000000)⟩, ⟨234, true, (421759/1000000)⟩, ⟨18, true, (117199/250000)⟩, ⟨48, true, (235219/500000)⟩, ⟨37, true, (349279/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨169, true, (3433/31250)⟩, ⟨567, true, (3037/25000)⟩, ⟨359, true, (448209/1000000)⟩, ⟨248, true, (392653/1000000)⟩, ⟨234, true, (421759/1000000)⟩, ⟨18, true, (117199/250000)⟩, ⟨48, true, (235219/500000)⟩, ⟨37, true, (349279/1000000)⟩, ⟨13, true, (202479/500000)⟩, ⟨79, true, (34471/200000)⟩, ⟨357, true, (225421/1000000)⟩, ⟨568, true, (243199/1000000)⟩, ⟨468, true, (202101/1000000)⟩, ⟨47, true, (148139/1000000)⟩, ⟨46, true, (175337/1000000)⟩, ⟨168, true, (85307/500000)⟩, ⟨346, true, (97931/500000)⟩, ⟨126, true, (195409/1000000)⟩, ⟨479, true, (1877/20000)⟩, ⟨137, true, (171781/1000000)⟩, ⟨36, true, (13347/125000)⟩, ⟨146, true, (200359/500000)⟩, ⟨15, true, (36479/100000)⟩, ⟨27, true, (112737/1000000)⟩, ⟨17, true, (35447/200000)⟩, ⟨157, true, (18911/200000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 24, 25, 30, 33, 34, 37, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [40, 12, 63, 14, 74, 4, 62], ⟨236, true, (33401/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 26, 25, 66, 15, 27, 22], ⟨467, true, (177591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 18, 62, 1, 74, 70, 68], ⟨56, true, (259341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 19, 63, 2, 26, 10, 16], ⟨67, true, (76617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 53, 23, 62, 61, 56], ⟨157, true, (47459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 54, 24, 63, 7, 55, 51], ⟨579, true, (130689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 24, 59, 64, 62, 27, 6], ⟨167, true, (134217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 1, 60, 17, 15, 29, 71], ⟨17, true, (180711/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (180711/1000000)⟩, ⟨167, true, (134217/1000000)⟩, ⟨579, true, (130689/1000000)⟩, ⟨157, true, (47459/500000)⟩, ⟨67, true, (76617/500000)⟩, ⟨56, true, (259341/1000000)⟩, ⟨467, true, (177591/1000000)⟩, ⟨236, true, (33401/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [36, 1, 9, 3, 80, 79, 78], ⟨27, true, (113/1000)⟩⟩, ⟨.polynomial 29, [29, 5, 64], ⟨37, true, (35301/100000)⟩⟩, ⟨.polynomial 30, [75, 2, 5], ⟨15, true, (368629/1000000)⟩⟩, ⟨.polynomial 31, [8, 74, 22], ⟨58, true, (29777/50000)⟩⟩, ⟨.polynomial 38, [77, 21, 6], ⟨59, true, (99011/250000)⟩⟩, ⟨.polynomial 3, [12, 30, 69], ⟨123, true, (422013/1000000)⟩⟩, ⟨.polynomial 32, [63, 12, 7], ⟨146, true, (50601/125000)⟩⟩, ⟨.polynomial 4, [83, 78, 82, 12, 53], ⟨36, true, (5339/50000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (5339/50000)⟩, ⟨146, true, (50601/125000)⟩, ⟨123, true, (422013/1000000)⟩, ⟨59, true, (99011/250000)⟩, ⟨58, true, (29777/50000)⟩, ⟨15, true, (368629/1000000)⟩, ⟨37, true, (35301/100000)⟩, ⟨27, true, (113/1000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [24, 62, 80, 73, 55], ⟨139, true, (37743/250000)⟩⟩, ⟨.polynomial 8, [62, 85, 70, 6, 0, 82, 54], ⟨137, true, (86231/500000)⟩⟩, ⟨.polynomial 39, [67, 5, 63, 84, 66, 83, 57], ⟨479, true, (18989/200000)⟩⟩, ⟨.polynomial 9, [80, 82, 4, 88, 79, 24, 59], ⟨126, true, (197279/1000000)⟩⟩, ⟨.polynomial 33, [79, 83, 5, 87, 76, 26, 56], ⟨346, true, (98741/500000)⟩⟩, ⟨.polynomial 10, [78, 84, 68, 88, 77, 9, 57], ⟨356, true, (52331/250000)⟩⟩, ⟨.polynomial 11, [37, 95, 85, 83, 27, 82, 55], ⟨16, true, (519/2500)⟩⟩, ⟨.polynomial 12, [79, 26, 77, 84, 50, 83, 58], ⟨168, true, (21433/125000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (21433/125000)⟩, ⟨16, true, (519/2500)⟩, ⟨356, true, (52331/250000)⟩, ⟨346, true, (98741/500000)⟩, ⟨126, true, (197279/1000000)⟩, ⟨479, true, (18989/200000)⟩, ⟨137, true, (86231/500000)⟩, ⟨139, true, (37743/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [97, 80, 84, 32, 94, 83, 58], ⟨46, true, (44083/250000)⟩⟩, ⟨.polynomial 34, [95, 52, 88, 11, 94, 81, 67], ⟨268, true, (24571/250000)⟩⟩, ⟨.polynomial 14, [92, 8, 77, 34, 91, 85, 56], ⟨47, true, (18629/125000)⟩⟩, ⟨.polynomial 15, [2, 54, 90, 86, 33, 83, 69], ⟨468, true, (203531/1000000)⟩⟩, ⟨.polynomial 16, [25, 55, 91, 85, 16, 84, 70], ⟨568, true, (30439/125000)⟩⟩, ⟨.polynomial 19, [97, 78, 94, 88, 19, 81, 70], ⟨357, true, (45207/200000)⟩⟩, ⟨.polynomial 35, [98, 75, 19, 83, 38, 24, 60], ⟨79, true, (10889/62500)⟩⟩, ⟨.polynomial 21, [15, 8, 87], ⟨13, true, (20369/50000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (20369/50000)⟩, ⟨79, true, (10889/62500)⟩, ⟨357, true, (45207/200000)⟩, ⟨568, true, (30439/125000)⟩, ⟨468, true, (203531/1000000)⟩, ⟨47, true, (18629/125000)⟩, ⟨268, true, (24571/250000)⟩, ⟨46, true, (44083/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨13, true, (20369/50000)⟩, ⟨79, true, (10889/62500)⟩, ⟨357, true, (45207/200000)⟩, ⟨568, true, (30439/125000)⟩, ⟨468, true, (203531/1000000)⟩, ⟨47, true, (18629/125000)⟩, ⟨268, true, (24571/250000)⟩, ⟨46, true, (44083/250000)⟩, ⟨168, true, (21433/125000)⟩, ⟨16, true, (519/2500)⟩, ⟨356, true, (52331/250000)⟩, ⟨346, true, (98741/500000)⟩, ⟨126, true, (197279/1000000)⟩, ⟨479, true, (18989/200000)⟩, ⟨137, true, (86231/500000)⟩, ⟨139, true, (37743/250000)⟩, ⟨36, true, (5339/50000)⟩, ⟨146, true, (50601/125000)⟩, ⟨15, true, (368629/1000000)⟩, ⟨27, true, (113/1000)⟩, ⟨17, true, (180711/1000000)⟩, ⟨579, true, (130689/1000000)⟩, ⟨157, true, (47459/500000)⟩, ⟨67, true, (76617/500000)⟩, ⟨56, true, (259341/1000000)⟩, ⟨236, true, (33401/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 24, 26, 27, 28, 29, 31, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [16, 23, 55], ⟨37, true, (176507/500000)⟩⟩, ⟨.polynomial 24, [8, 64, 5], ⟨48, true, (472863/1000000)⟩⟩, ⟨.polynomial 40, [11, 65, 10], ⟨18, true, (7376/15625)⟩⟩, ⟨.polynomial 36, [28, 63, 14], ⟨234, true, (212043/500000)⟩⟩, ⟨.polynomial 26, [64, 10, 8], ⟨248, true, (78963/200000)⟩⟩, ⟨.polynomial 27, [7, 58, 26], ⟨359, true, (112431/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 17, 13, 22, 71, 8, 57], ⟨567, true, (60887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 17, 31, 23, 71, 22, 53], ⟨169, true, (110153/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (110153/1000000)⟩, ⟨567, true, (60887/500000)⟩, ⟨359, true, (112431/250000)⟩, ⟨248, true, (78963/200000)⟩, ⟨234, true, (212043/500000)⟩, ⟨18, true, (7376/15625)⟩, ⟨48, true, (472863/1000000)⟩, ⟨37, true, (176507/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 12, 71, 15, 82, 4, 70], ⟨236, true, (133891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 31, 29, 74, 16, 35, 26], ⟨467, true, (178333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 21, 70, 1, 82, 78, 76], ⟨56, true, (259353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 22, 71, 2, 30, 10, 16], ⟨67, true, (15413/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 61, 26, 70, 69, 64], ⟨157, true, (47507/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 62, 27, 71, 7, 63, 59], ⟨579, true, (2617/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 27, 67, 72, 70, 31, 6], ⟨167, true, (134789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 1, 68, 17, 15, 33, 79], ⟨17, true, (181673/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (181673/1000000)⟩, ⟨167, true, (134789/1000000)⟩, ⟨579, true, (2617/20000)⟩, ⟨157, true, (47507/500000)⟩, ⟨67, true, (15413/100000)⟩, ⟨56, true, (259353/1000000)⟩, ⟨467, true, (178333/1000000)⟩, ⟨236, true, (133891/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [44, 1, 9, 3, 88, 87, 86], ⟨27, true, (22617/200000)⟩⟩, ⟨.polynomial 29, [33, 5, 72], ⟨37, true, (35391/100000)⟩⟩, ⟨.polynomial 30, [83, 2, 5], ⟨15, true, (369687/1000000)⟩⟩, ⟨.polynomial 31, [8, 82, 22], ⟨58, true, (119173/200000)⟩⟩, ⟨.polynomial 38, [85, 21, 6], ⟨59, true, (199037/500000)⟩⟩, ⟨.polynomial 3, [12, 33, 77], ⟨123, true, (42417/100000)⟩⟩, ⟨.polynomial 32, [71, 12, 7], ⟨146, true, (203061/500000)⟩⟩, ⟨.polynomial 4, [91, 86, 90, 12, 61], ⟨36, true, (53391/500000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (53391/500000)⟩, ⟨146, true, (203061/500000)⟩, ⟨123, true, (42417/100000)⟩, ⟨59, true, (199037/500000)⟩, ⟨58, true, (119173/200000)⟩, ⟨15, true, (369687/1000000)⟩, ⟨37, true, (35391/100000)⟩, ⟨27, true, (22617/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨36, true, (53391/500000)⟩, ⟨146, true, (203061/500000)⟩, ⟨123, true, (42417/100000)⟩, ⟨59, true, (199037/500000)⟩, ⟨58, true, (119173/200000)⟩, ⟨15, true, (369687/1000000)⟩, ⟨37, true, (35391/100000)⟩, ⟨27, true, (22617/200000)⟩, ⟨17, true, (181673/1000000)⟩, ⟨579, true, (2617/20000)⟩, ⟨157, true, (47507/500000)⟩, ⟨67, true, (15413/100000)⟩, ⟨56, true, (259353/1000000)⟩, ⟨236, true, (133891/1000000)⟩, ⟨248, true, (78963/200000)⟩, ⟨18, true, (7376/15625)⟩, ⟨48, true, (472863/1000000)⟩, ⟨13, true, (20369/50000)⟩, ⟨168, true, (21433/125000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 19, 21, 22, 24, 32, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [17, 38, 56, 49, 31], ⟨139, true, (75657/500000)⟩⟩, ⟨.polynomial 8, [38, 61, 46, 6, 0, 58, 31], ⟨137, true, (8633/50000)⟩⟩, ⟨.polynomial 39, [43, 5, 39, 60, 42, 59, 33], ⟨479, true, (95231/1000000)⟩⟩, ⟨.polynomial 33, [54, 58, 4, 62, 51, 19, 32], ⟨346, true, (197971/1000000)⟩⟩, ⟨.polynomial 10, [53, 59, 43, 63, 52, 8, 33], ⟨356, true, (41873/200000)⟩⟩, ⟨.polynomial 11, [23, 70, 60, 58, 20, 57, 31], ⟨16, true, (13019/62500)⟩⟩, ⟨.polynomial 12, [54, 20, 52, 59, 26, 58, 34], ⟨168, true, (171769/1000000)⟩⟩, ⟨.polynomial 13, [72, 55, 59, 24, 69, 58, 34], ⟨46, true, (176673/1000000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (176673/1000000)⟩, ⟨168, true, (171769/1000000)⟩, ⟨16, true, (13019/62500)⟩, ⟨356, true, (41873/200000)⟩, ⟨346, true, (197971/1000000)⟩, ⟨479, true, (95231/1000000)⟩, ⟨137, true, (8633/50000)⟩, ⟨139, true, (75657/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [70, 28, 63, 10, 69, 56, 42], ⟨268, true, (24647/250000)⟩⟩, ⟨.polynomial 14, [67, 7, 52, 26, 66, 60, 32], ⟨47, true, (149331/1000000)⟩⟩, ⟨.polynomial 15, [2, 30, 65, 61, 26, 58, 44], ⟨468, true, (203959/1000000)⟩⟩, ⟨.polynomial 16, [23, 31, 66, 60, 15, 59, 45], ⟨568, true, (243561/1000000)⟩⟩, ⟨.polynomial 19, [72, 53, 69, 63, 18, 56, 45], ⟨357, true, (113091/500000)⟩⟩, ⟨.polynomial 35, [73, 50, 18, 58, 30, 22, 36], ⟨79, true, (43693/250000)⟩⟩, ⟨.polynomial 21, [14, 8, 62], ⟨13, true, (204043/500000)⟩⟩, ⟨.polynomial 22, [15, 26, 62], ⟨37, true, (44239/125000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (44239/125000)⟩, ⟨13, true, (204043/500000)⟩, ⟨79, true, (43693/250000)⟩, ⟨357, true, (113091/500000)⟩, ⟨568, true, (243561/1000000)⟩, ⟨468, true, (203959/1000000)⟩, ⟨47, true, (149331/1000000)⟩, ⟨268, true, (24647/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [8, 71, 5], ⟨48, true, (14801/31250)⟩⟩, ⟨.polynomial 40, [11, 72, 10], ⟨18, true, (473073/1000000)⟩⟩, ⟨.polynomial 36, [31, 70, 14], ⟨234, true, (212431/500000)⟩⟩, ⟨.polynomial 26, [71, 10, 8], ⟨248, true, (395547/1000000)⟩⟩, ⟨.polynomial 27, [7, 65, 29], ⟨359, true, (28127/62500)⟩⟩, ⟨.polynomial 37, [2], ⟨123, true, (212431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 18, 14, 22, 79, 9, 65], ⟨567, true, (121861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 18, 35, 23, 79, 22, 61], ⟨169, true, (22051/200000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (22051/200000)⟩, ⟨567, true, (121861/1000000)⟩, ⟨123, true, (212431/500000)⟩, ⟨359, true, (28127/62500)⟩, ⟨248, true, (395547/1000000)⟩, ⟨234, true, (212431/500000)⟩, ⟨18, true, (473073/1000000)⟩, ⟨48, true, (14801/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [56, 13, 79, 16, 90, 5, 78], ⟨236, true, (133987/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 35, 33, 82, 17, 44, 26], ⟨467, true, (178573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 22, 78, 1, 90, 86, 84], ⟨56, true, (64839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 23, 79, 2, 34, 11, 17], ⟨67, true, (77189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 69, 26, 78, 77, 72], ⟨157, true, (47521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 70, 27, 79, 8, 71, 67], ⟨579, true, (65441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 27, 75, 80, 78, 31, 6], ⟨167, true, (5399/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [53, 1, 76, 18, 16, 36, 87], ⟨17, true, (9097/50000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (9097/50000)⟩, ⟨167, true, (5399/40000)⟩, ⟨579, true, (65441/500000)⟩, ⟨157, true, (47521/500000)⟩, ⟨67, true, (77189/500000)⟩, ⟨56, true, (64839/250000)⟩, ⟨467, true, (178573/1000000)⟩, ⟨236, true, (133987/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨17, true, (9097/50000)⟩, ⟨167, true, (5399/40000)⟩, ⟨579, true, (65441/500000)⟩, ⟨157, true, (47521/500000)⟩, ⟨67, true, (77189/500000)⟩, ⟨56, true, (64839/250000)⟩, ⟨467, true, (178573/1000000)⟩, ⟨236, true, (133987/1000000)⟩, ⟨567, true, (121861/1000000)⟩, ⟨123, true, (212431/500000)⟩, ⟨248, true, (395547/1000000)⟩, ⟨18, true, (473073/1000000)⟩, ⟨48, true, (14801/31250)⟩, ⟨13, true, (204043/500000)⟩, ⟨79, true, (43693/250000)⟩, ⟨568, true, (243561/1000000)⟩, ⟨168, true, (171769/1000000)⟩, ⟨36, true, (53391/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 17, 18, 20, 25, 32, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [20, 1, 8, 3, 63, 62, 61], ⟨27, true, (113113/1000000)⟩⟩, ⟨.polynomial 29, [18, 5, 47], ⟨37, true, (4427/12500)⟩⟩, ⟨.polynomial 30, [58, 2, 5], ⟨15, true, (184991/500000)⟩⟩, ⟨.polynomial 31, [8, 57, 18], ⟨58, true, (595917/1000000)⟩⟩, ⟨.polynomial 38, [60, 18, 6], ⟨59, true, (199327/500000)⟩⟩, ⟨.polynomial 32, [45, 11, 6], ⟨146, true, (101637/250000)⟩⟩, ⟨.polynomial 6, [19, 43, 61, 54, 36], ⟨139, true, (151413/1000000)⟩⟩, ⟨.polynomial 8, [43, 66, 51, 4, 0, 63, 36], ⟨137, true, (34543/200000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (34543/200000)⟩, ⟨139, true, (151413/1000000)⟩, ⟨146, true, (101637/250000)⟩, ⟨59, true, (199327/500000)⟩, ⟨58, true, (595917/1000000)⟩, ⟨15, true, (184991/500000)⟩, ⟨37, true, (4427/12500)⟩, ⟨27, true, (113113/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 39, [48, 3, 44, 65, 47, 64, 38], ⟨479, true, (95313/1000000)⟩⟩, ⟨.polynomial 33, [59, 63, 3, 67, 56, 21, 37], ⟨346, true, (198127/1000000)⟩⟩, ⟨.polynomial 10, [58, 64, 48, 68, 57, 6, 38], ⟨356, true, (209371/1000000)⟩⟩, ⟨.polynomial 11, [27, 75, 65, 63, 22, 62, 36], ⟨16, true, (104267/500000)⟩⟩, ⟨.polynomial 12, [59, 22, 57, 64, 31, 63, 39], ⟨168, true, (5371/31250)⟩⟩, ⟨.polynomial 13, [77, 60, 64, 26, 74, 63, 39], ⟨46, true, (44193/250000)⟩⟩, ⟨.polynomial 34, [75, 33, 68, 23, 74, 61, 47], ⟨268, true, (49343/500000)⟩⟩, ⟨.polynomial 14, [72, 7, 57, 28, 71, 65, 37], ⟨47, true, (149417/1000000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (149417/1000000)⟩, ⟨268, true, (49343/500000)⟩, ⟨46, true, (44193/250000)⟩, ⟨168, true, (5371/31250)⟩, ⟨16, true, (104267/500000)⟩, ⟨356, true, (209371/1000000)⟩, ⟨346, true, (198127/1000000)⟩, ⟨479, true, (95313/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [2, 35, 70, 66, 28, 63, 49], ⟨468, true, (51023/250000)⟩⟩, ⟨.polynomial 19, [76, 57, 73, 67, 15, 60, 49], ⟨357, true, (226223/1000000)⟩⟩, ⟨.polynomial 21, [35, 6, 65], ⟨13, true, (102079/250000)⟩⟩, ⟨.polynomial 24, [5, 73, 2], ⟨48, true, (59233/125000)⟩⟩, ⟨.polynomial 40, [8, 74, 7], ⟨18, true, (236703/500000)⟩⟩, ⟨.polynomial 36, [28, 72, 11], ⟨234, true, (212557/500000)⟩⟩, ⟨.polynomial 26, [73, 7, 5], ⟨248, true, (197889/500000)⟩⟩, ⟨.polynomial 27, [5, 67, 25], ⟨359, true, (90021/200000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (90021/200000)⟩, ⟨248, true, (197889/500000)⟩, ⟨234, true, (212557/500000)⟩, ⟨18, true, (236703/500000)⟩, ⟨48, true, (59233/125000)⟩, ⟨13, true, (102079/250000)⟩, ⟨357, true, (226223/1000000)⟩, ⟨468, true, (51023/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [2], ⟨123, true, (212557/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 15, 11, 42, 81, 7, 67], ⟨567, true, (121887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 15, 31, 43, 81, 19, 63], ⟨169, true, (27571/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [58, 10, 81, 13, 92, 5, 80], ⟨236, true, (67009/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 31, 28, 84, 14, 46, 22], ⟨467, true, (178649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 19, 80, 1, 28, 27, 13], ⟨67, true, (154451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 70, 22, 79, 78, 73], ⟨157, true, (95049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 71, 23, 80, 7, 72, 68], ⟨579, true, (13089/100000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (13089/100000)⟩, ⟨157, true, (95049/1000000)⟩, ⟨67, true, (154451/1000000)⟩, ⟨467, true, (178649/1000000)⟩, ⟨236, true, (67009/500000)⟩, ⟨169, true, (27571/250000)⟩, ⟨567, true, (121887/1000000)⟩, ⟨123, true, (212557/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨579, true, (13089/100000)⟩, ⟨157, true, (95049/1000000)⟩, ⟨67, true, (154451/1000000)⟩, ⟨467, true, (178649/1000000)⟩, ⟨236, true, (67009/500000)⟩, ⟨169, true, (27571/250000)⟩, ⟨567, true, (121887/1000000)⟩, ⟨123, true, (212557/500000)⟩, ⟨248, true, (197889/500000)⟩, ⟨18, true, (236703/500000)⟩, ⟨48, true, (59233/125000)⟩, ⟨13, true, (102079/250000)⟩, ⟨357, true, (226223/1000000)⟩, ⟨168, true, (5371/31250)⟩, ⟨479, true, (95313/1000000)⟩, ⟨146, true, (101637/250000)⟩, ⟨15, true, (184991/500000)⟩, ⟨36, true, (53391/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 19, 23, 26, 29, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [22, 14, 39, 44, 42, 15, 5], ⟨167, true, (67517/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [21, 1, 40, 13, 12, 17, 51], ⟨17, true, (9101/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [21, 1, 8, 3, 60, 59, 58], ⟨27, true, (56561/500000)⟩⟩, ⟨.polynomial 29, [20, 5, 44], ⟨37, true, (354233/1000000)⟩⟩, ⟨.polynomial 30, [55, 2, 5], ⟨15, true, (370069/1000000)⟩⟩, ⟨.polynomial 32, [40, 8, 4], ⟨146, true, (406683/1000000)⟩⟩, ⟨.polynomial 6, [17, 40, 56, 49, 35], ⟨139, true, (30289/200000)⟩⟩, ⟨.polynomial 8, [40, 61, 46, 2, 0, 58, 35], ⟨137, true, (43183/250000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (43183/250000)⟩, ⟨139, true, (30289/200000)⟩, ⟨146, true, (406683/1000000)⟩, ⟨15, true, (370069/1000000)⟩, ⟨37, true, (354233/1000000)⟩, ⟨27, true, (56561/500000)⟩, ⟨17, true, (9101/50000)⟩, ⟨167, true, (67517/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [53, 57, 2, 61, 50, 18, 35], ⟨346, true, (7927/40000)⟩⟩, ⟨.polynomial 11, [22, 68, 58, 56, 18, 55, 33], ⟨16, true, (208611/1000000)⟩⟩, ⟨.polynomial 12, [52, 18, 50, 57, 28, 56, 36], ⟨168, true, (2686/15625)⟩⟩, ⟨.polynomial 13, [70, 53, 57, 22, 67, 56, 36], ⟨46, true, (35361/200000)⟩⟩, ⟨.polynomial 34, [68, 30, 61, 19, 67, 54, 44], ⟨268, true, (98721/1000000)⟩⟩, ⟨.polynomial 14, [65, 5, 50, 24, 64, 58, 34], ⟨47, true, (29889/200000)⟩⟩, ⟨.polynomial 15, [2, 32, 63, 59, 24, 56, 46], ⟨468, true, (204133/1000000)⟩⟩, ⟨.polynomial 19, [69, 50, 66, 60, 11, 53, 46], ⟨357, true, (45247/200000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (45247/200000)⟩, ⟨468, true, (204133/1000000)⟩, ⟨47, true, (29889/200000)⟩, ⟨268, true, (98721/1000000)⟩, ⟨46, true, (35361/200000)⟩, ⟨168, true, (2686/15625)⟩, ⟨16, true, (208611/1000000)⟩, ⟨346, true, (7927/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [33, 6, 58], ⟨13, true, (408393/1000000)⟩⟩, ⟨.polynomial 40, [7, 66, 6], ⟨18, true, (94703/200000)⟩⟩, ⟨.polynomial 36, [22, 64, 9], ⟨234, true, (425193/1000000)⟩⟩, ⟨.polynomial 26, [65, 6, 4], ⟨248, true, (197927/500000)⟩⟩, ⟨.polynomial 27, [4, 59, 20], ⟨359, true, (3601/8000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 6, 70, 9, 81, 2, 69], ⟨236, true, (33507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 13, 68, 0, 19, 18, 8], ⟨67, true, (154473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 58, 15, 67, 66, 61], ⟨157, true, (23763/250000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (23763/250000)⟩, ⟨67, true, (154473/1000000)⟩, ⟨236, true, (33507/250000)⟩, ⟨359, true, (3601/8000)⟩, ⟨248, true, (197927/500000)⟩, ⟨234, true, (425193/1000000)⟩, ⟨18, true, (94703/200000)⟩, ⟨13, true, (408393/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨157, true, (23763/250000)⟩, ⟨67, true, (154473/1000000)⟩, ⟨359, true, (3601/8000)⟩, ⟨248, true, (197927/500000)⟩, ⟨18, true, (94703/200000)⟩, ⟨13, true, (408393/1000000)⟩, ⟨357, true, (45247/200000)⟩, ⟨168, true, (2686/15625)⟩, ⟨137, true, (43183/250000)⟩, ⟨15, true, (370069/1000000)⟩, ⟨36, true, (53391/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (261319224149/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 4, 6, 7, 8, 13, 16, 19, 41, 42, 44, 45, 47, 48, 50, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 78, 83] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 23, 8, 31, 2, 24, 22], ⟨579, true, (32723/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [13, 0, 27, 7, 6, 10, 37], ⟨17, true, (36409/200000)⟩⟩, ⟨.polynomial 29, [12, 3, 30], ⟨37, true, (70851/200000)⟩⟩, ⟨.polynomial 30, [40, 1, 3], ⟨15, true, (370097/1000000)⟩⟩, ⟨.polynomial 6, [9, 26, 40, 34, 22], ⟨139, true, (4733/31250)⟩⟩, ⟨.polynomial 8, [26, 43, 31, 1, 0, 42, 22], ⟨137, true, (172737/1000000)⟩⟩, ⟨.polynomial 11, [13, 45, 41, 40, 10, 39, 21], ⟨16, true, (41727/200000)⟩⟩, ⟨.polynomial 12, [36, 10, 34, 41, 18, 40, 23], ⟨168, true, (34383/200000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (34383/200000)⟩, ⟨16, true, (41727/200000)⟩, ⟨137, true, (172737/1000000)⟩, ⟨139, true, (4733/31250)⟩, ⟨15, true, (370097/1000000)⟩, ⟨37, true, (70851/200000)⟩, ⟨17, true, (36409/200000)⟩, ⟨579, true, (32723/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 19, [46, 31, 45, 40, 5, 33, 27], ⟨357, true, (226239/1000000)⟩⟩, ⟨.polynomial 21, [19, 2, 38], ⟨13, true, (408417/1000000)⟩⟩, ⟨.polynomial 40, [3, 45, 2], ⟨18, true, (9471/20000)⟩⟩, ⟨.polynomial 27, [2, 37, 10], ⟨359, true, (450131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [26, 35, 6, 43, 42, 37], ⟨157, true, (95053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 36, 7, 44, 1, 37, 35], ⟨579, true, (130893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 0, 40, 5, 4, 10, 50], ⟨17, true, (182053/1000000)⟩⟩, ⟨.polynomial 30, [52, 0, 2], ⟨15, true, (185053/500000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (185053/500000)⟩, ⟨17, true, (182053/1000000)⟩, ⟨579, true, (130893/1000000)⟩, ⟨157, true, (95053/1000000)⟩, ⟨359, true, (450131/1000000)⟩, ⟨18, true, (9471/20000)⟩, ⟨13, true, (408417/1000000)⟩, ⟨357, true, (226239/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨15, true, (185053/500000)⟩, ⟨579, true, (130893/1000000)⟩, ⟨18, true, (9471/20000)⟩, ⟨13, true, (408417/1000000)⟩, ⟨168, true, (34383/200000)⟩, ⟨36, true, (53391/500000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked35 : references state34 [0, 2, 5, 6, 8, 26, 29, 31, 36, 37, 42, 45, 49, 50, 51, 53, 54, 55] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [4, 17, 14, 13, 2, 12, 7], ⟨16, true, (208643/1000000)⟩⟩, ⟨.polynomial 35, [17, 10, 1, 11, 4, 2, 7], ⟨79, true, (10937/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [10, 13, 1, 7, 0, 12, 11], ⟨679, true, (104553/1000000)⟩⟩]
def state35 : List Endpoint := [⟨679, true, (104553/1000000)⟩, ⟨79, true, (10937/62500)⟩, ⟨16, true, (208643/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-104553/1000000),[])]
def factor1 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨679, true, (104553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((104553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((314399/1000000),(110777/200000)), ((544009/1000000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(410637/1000000)), ((101431/125000),1)]

def cutGroup0 : List Cut := [⟨0,8,true,(314399/1000000)⟩, ⟨0,12,false,(410637/1000000)⟩, ⟨1,9,true,(544009/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact coordinate_bounds p hbox hs hstate35


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmp
