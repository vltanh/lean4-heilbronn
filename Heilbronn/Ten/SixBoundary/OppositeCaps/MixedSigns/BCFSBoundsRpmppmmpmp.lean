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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-71569352173/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-738840132859/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((27365314193/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7347681/126002000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-835290642099/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2803302363999/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2066449609/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1391758919213/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-478203933599/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-61671270351/3137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (20928365349/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (12944349856339/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10141024284377/50200000000000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (17404327410163/50200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20928365349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25955370257/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25955370257/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25919126359/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25919126359/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51981353089/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51981353089/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (12944349856339/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-12944349856339/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66770303/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66770303/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (10141024284377/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-10141024284377/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (22588749/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22588749/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (17404327410163/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-17404327410163/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107999750537/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107999750537/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 52, 38], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [83, 51, 81, 55, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [59, 54, 58, 55, 12], ⟨126, true, (35067/250000)⟩⟩, ⟨.polynomial 3, [59, 54, 57, 55, 13], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [81, 46, 79, 48, 24], ⟨356, true, (151061/1000000)⟩⟩, ⟨.polynomial 5, [67, 50, 64, 52, 19], ⟨138, true, (321/3125)⟩⟩, ⟨.polynomial 6, [61, 38, 60, 39, 15], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [87, 39, 72, 64, 25], ⟨129, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (321/3125)⟩, ⟨356, true, (151061/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (35067/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 37, 73, 52, 25], ⟨139, true, (114283/1000000)⟩⟩, ⟨.polynomial 9, [63, 38, 1, 44, 15], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 10, [34, 87, 50, 80, 1, 79, 26], ⟨137, true, (131509/1000000)⟩⟩, ⟨.polynomial 11, [10, 74, 46, 89, 65, 80, 17], ⟨47, true, (3331/25000)⟩⟩, ⟨.polynomial 12, [59, 76, 46, 85, 54, 83, 27], ⟨346, true, (31123/250000)⟩⟩, ⟨.polynomial 13, [12, 78, 52, 11, 70, 80, 20], ⟨49, true, (141899/500000)⟩⟩, ⟨.polynomial 14, [90, 66, 56, 95, 89, 67, 27], ⟨16, true, (12341/125000)⟩⟩, ⟨.polynomial 15, [96, 57, 67, 91, 94, 59, 27], ⟨56, true, (27751/200000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (27751/200000)⟩, ⟨16, true, (12341/125000)⟩, ⟨49, true, (141899/500000)⟩, ⟨346, true, (31123/250000)⟩, ⟨47, true, (3331/25000)⟩, ⟨137, true, (131509/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (114283/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 10, 80, 63, 87, 58, 36], ⟨468, true, (23439/200000)⟩⟩, ⟨.polynomial 17, [1, 11, 81, 61, 85, 59, 37], ⟨568, true, (135879/1000000)⟩⟩, ⟨.polynomial 18, [17, 60, 70, 65, 74, 62, 30], ⟨456, true, (89747/500000)⟩⟩, ⟨.polynomial 19, [75, 8, 68, 66, 74, 61, 31], ⟨467, true, (121251/1000000)⟩⟩, ⟨.polynomial 20, [97, 53, 89, 67, 94, 59, 38], ⟨357, true, (168031/1000000)⟩⟩, ⟨.polynomial 21, [81, 11, 61, 78, 79, 54, 26], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 22, [104, 50, 8, 74, 20, 3, 30], ⟨56, true, (140063/1000000)⟩⟩, ⟨.polynomial 23, [105, 54, 80, 92, 103, 60, 41], ⟨257, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (131659/1000000)⟩, ⟨56, true, (140063/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨357, true, (168031/1000000)⟩, ⟨467, true, (121251/1000000)⟩, ⟨456, true, (89747/500000)⟩, ⟨568, true, (135879/1000000)⟩, ⟨468, true, (23439/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 47, 14, 73, 16, 4, 32], ⟨167, true, (97451/1000000)⟩⟩, ⟨.polynomial 25, [82, 48, 58, 21, 80, 50, 26], ⟨127, true, (154557/1000000)⟩⟩, ⟨.polynomial 26, [103, 50, 96, 66, 102, 53, 29], ⟨79, true, (58251/500000)⟩⟩, ⟨.polynomial 27, [102, 12, 69], ⟨13, true, (35591/125000)⟩⟩, ⟨.polynomial 28, [16, 94, 61], ⟨14, true, (7981/25000)⟩⟩, ⟨.polynomial 29, [101, 93, 12], ⟨48, true, (60639/200000)⟩⟩, ⟨.polynomial 30, [99, 3, 57], ⟨59, true, (151251/500000)⟩⟩, ⟨.polynomial 31, [92, 28, 73], ⟨123, true, (81567/250000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (81567/250000)⟩, ⟨59, true, (151251/500000)⟩, ⟨48, true, (60639/200000)⟩, ⟨14, true, (7981/25000)⟩, ⟨13, true, (35591/125000)⟩, ⟨79, true, (58251/500000)⟩, ⟨127, true, (154557/1000000)⟩, ⟨167, true, (97451/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 84, 13], ⟨245, true, (182747/500000)⟩⟩, ⟨.polynomial 33, [9, 7, 64], ⟨125, true, (23701/62500)⟩⟩, ⟨.polynomial 34, [86, 82, 16], ⟨258, true, (321879/1000000)⟩⟩, ⟨.polynomial 35, [11, 13, 62], ⟨259, true, (89751/250000)⟩⟩, ⟨.polynomial 36, [69, 16, 11], ⟨146, true, (155851/500000)⟩⟩, ⟨.polynomial 37, [17, 30, 60], ⟨469, true, (31749/100000)⟩⟩, ⟨.polynomial 38, [108, 38], ⟨16, true, (6411/62500)⟩⟩, ⟨.polynomial 39, [11, 58], ⟨17, true, (52341/500000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (52341/500000)⟩, ⟨16, true, (6411/62500)⟩, ⟨469, true, (31749/100000)⟩, ⟨146, true, (155851/500000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (321879/1000000)⟩, ⟨125, true, (23701/62500)⟩, ⟨245, true, (182747/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (52341/500000)⟩, ⟨16, true, (6411/62500)⟩, ⟨469, true, (31749/100000)⟩, ⟨146, true, (155851/500000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (321879/1000000)⟩, ⟨125, true, (23701/62500)⟩, ⟨245, true, (182747/500000)⟩, ⟨123, true, (81567/250000)⟩, ⟨59, true, (151251/500000)⟩, ⟨48, true, (60639/200000)⟩, ⟨14, true, (7981/25000)⟩, ⟨13, true, (35591/125000)⟩, ⟨79, true, (58251/500000)⟩, ⟨127, true, (154557/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (140063/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨357, true, (168031/1000000)⟩, ⟨456, true, (89747/500000)⟩, ⟨346, true, (31123/250000)⟩, ⟨47, true, (3331/25000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (114283/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (321/3125)⟩, ⟨356, true, (151061/1000000)⟩, ⟨126, true, (35067/250000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (12944349856339/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10141024284377/50200000000000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 27, 28, 30, 31, 32, 34, 35, 37, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 66, 69, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 94, 96, 97, 99, 104, 105, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 20, 75, 78, 73, 18, 55], ⟨567, true, (101457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 27, 17, 79, 11, 63, 55], ⟨468, true, (64613/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 54, 2, 23, 11, 55, 51], ⟨579, true, (951/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 54, 3, 76, 84, 69, 30], ⟨267, true, (4983/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [45, 1, 17, 77, 87, 11, 71], ⟨247, true, (176373/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 2, 18, 78, 80, 24, 7], ⟨467, true, (139901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 54, 77, 7, 90, 14, 76], ⟨236, true, (12181/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 33, 73, 0, 87, 84, 80], ⟨67, true, (28993/250000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (28993/250000)⟩, ⟨236, true, (12181/100000)⟩, ⟨467, true, (139901/1000000)⟩, ⟨247, true, (176373/500000)⟩, ⟨267, true, (4983/50000)⟩, ⟨579, true, (951/8000)⟩, ⟨468, true, (64613/500000)⟩, ⟨567, true, (101457/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 67, 35, 1, 13, 68, 58], ⟨568, true, (155677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 68, 36, 2, 26, 66, 56], ⟨679, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [46, 68, 6, 3, 34, 33, 57], ⟨169, true, (97257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 30, 77, 79, 93, 22, 85], ⟨16, true, (74281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [47, 31, 78, 80, 81, 18], ⟨126, true, (2893/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 32, 79, 81, 80, 17], ⟨269, true, (70963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [49, 33, 80, 82, 48, 70], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [50, 34, 81, 83, 48, 68], ⟨469, false, (627687/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨269, true, (70963/500000)⟩, ⟨126, true, (2893/20000)⟩, ⟨16, true, (74281/500000)⟩, ⟨169, true, (97257/1000000)⟩, ⟨679, true, (3953/40000)⟩, ⟨568, true, (155677/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 19, 3, 84, 86, 78, 41], ⟨368, true, (94031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [51, 69, 31, 12, 56, 54], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 70, 32, 13, 85, 40], ⟨479, true, (112963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 71, 33, 14, 23, 72, 68], ⟨579, true, (15153/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 1, 77, 83, 79, 23, 9], ⟨167, true, (14841/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 1, 78, 39, 33, 95, 93], ⟨17, true, (73419/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 16, 74, 105, 104, 103], ⟨27, true, (64207/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 13, 4, 17, 92, 10, 47], ⟨127, true, (199701/1000000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (199701/1000000)⟩, ⟨27, true, (64207/500000)⟩, ⟨17, true, (73419/500000)⟩, ⟨167, true, (14841/125000)⟩, ⟨579, true, (15153/125000)⟩, ⟨479, true, (112963/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94031/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [8, 14, 5, 18, 91, 10], ⟨279, true, (134807/1000000)⟩⟩, ⟨.polynomial 40, [21, 4], ⟨124, true, (362619/500000)⟩⟩, ⟨.polynomial 41, [22, 16], ⟨249, true, (141067/200000)⟩⟩, ⟨.polynomial 42, [105, 15, 86], ⟨13, true, (167281/500000)⟩⟩, ⟨.polynomial 43, [106, 20, 86], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 44, [104, 100, 27], ⟨48, true, (157613/500000)⟩⟩, ⟨.polynomial 45, [51, 43, 11], ⟨49, true, (72541/200000)⟩⟩, ⟨.polynomial 46, [104, 9, 82], ⟨15, true, (166419/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (166419/500000)⟩, ⟨49, true, (72541/200000)⟩, ⟨48, true, (157613/500000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (167281/500000)⟩, ⟨249, true, (141067/200000)⟩, ⟨124, true, (362619/500000)⟩, ⟨279, true, (134807/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨15, true, (166419/500000)⟩, ⟨49, true, (72541/200000)⟩, ⟨48, true, (157613/500000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (167281/500000)⟩, ⟨249, true, (141067/200000)⟩, ⟨124, true, (362619/500000)⟩, ⟨279, true, (134807/1000000)⟩, ⟨127, true, (199701/1000000)⟩, ⟨27, true, (64207/500000)⟩, ⟨17, true, (73419/500000)⟩, ⟨167, true, (14841/125000)⟩, ⟨579, true, (15153/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94031/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (2893/20000)⟩, ⟨16, true, (74281/500000)⟩, ⟨679, true, (3953/40000)⟩, ⟨568, true, (155677/1000000)⟩, ⟨236, true, (12181/100000)⟩, ⟨467, true, (139901/1000000)⟩, ⟨247, true, (176373/500000)⟩, ⟨267, true, (4983/50000)⟩, ⟨567, true, (101457/1000000)⟩, ⟨245, true, (182747/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (140063/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (12944349856339/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10141024284377/50200000000000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 28, 31, 39, 47, 48, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 107, 108, 110, 111, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [28, 69, 20], ⟨58, true, (19437/50000)⟩⟩, ⟨.polynomial 48, [22, 18, 60], ⟨123, true, (17973/50000)⟩⟩, ⟨.polynomial 49, [39, 10, 54], ⟨247, false, (291897/500000)⟩⟩, ⟨.polynomial 50, [30, 11, 54], ⟨125, true, (10609/25000)⟩⟩, ⟨.polynomial 51, [70, 69, 24], ⟨258, true, (341677/1000000)⟩⟩, ⟨.polynomial 52, [32, 12, 17], ⟨259, true, (38769/100000)⟩⟩, ⟨.polynomial 53, [58, 28, 17], ⟨146, true, (351629/1000000)⟩⟩, ⟨.polynomial 54, [58, 32, 18], ⟨156, true, (62637/200000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (62637/200000)⟩, ⟨146, true, (351629/1000000)⟩, ⟨259, true, (38769/100000)⟩, ⟨258, true, (341677/1000000)⟩, ⟨125, true, (10609/25000)⟩, ⟨247, false, (291897/500000)⟩, ⟨123, true, (17973/50000)⟩, ⟨58, true, (19437/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [33, 20, 27], ⟨569, true, (160753/500000)⟩⟩, ⟨.polynomial 1, [87, 39, 86, 14, 46], ⟨29, true, (105779/1000000)⟩⟩, ⟨.polynomial 3, [77, 4, 15, 76, 48], ⟨269, true, (3683/25000)⟩⟩, ⟨.polynomial 56, [17, 35, 78, 19, 8], ⟨126, true, (77809/500000)⟩⟩, ⟨.polynomial 5, [10, 74, 80, 76, 53], ⟨138, true, (57029/500000)⟩⟩, ⟨.polynomial 6, [36, 42, 18, 65, 50], ⟨479, true, (57083/500000)⟩⟩, ⟨.polynomial 7, [91, 43, 84, 20, 58], ⟨129, true, (101641/1000000)⟩⟩, ⟨.polynomial 8, [19, 64, 85, 76, 58], ⟨139, true, (122113/1000000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (122113/1000000)⟩, ⟨129, true, (101641/1000000)⟩, ⟨479, true, (57083/500000)⟩, ⟨138, true, (57029/500000)⟩, ⟨126, true, (77809/500000)⟩, ⟨269, true, (3683/25000)⟩, ⟨29, true, (105779/1000000)⟩, ⟨569, true, (160753/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [21, 65, 1, 69, 50], ⟨149, true, (99667/1000000)⟩⟩, ⟨.polynomial 57, [43, 27, 73, 26, 23, 88, 52], ⟨47, true, (166471/1000000)⟩⟩, ⟨.polynomial 12, [82, 87, 11, 91, 77, 20, 60], ⟨346, true, (137937/1000000)⟩⟩, ⟨.polynomial 58, [80, 88, 11, 92, 78, 18, 61], ⟨356, true, (152403/1000000)⟩⟩, ⟨.polynomial 59, [79, 15, 34, 16, 7, 86, 60], ⟨168, true, (109279/1000000)⟩⟩, ⟨.polynomial 18, [47, 80, 87, 85, 88, 82, 60], ⟨456, true, (94939/500000)⟩⟩, ⟨.polynomial 20, [97, 74, 93, 86, 25, 78, 66], ⟨357, true, (171799/1000000)⟩⟩, ⟨.polynomial 60, [47, 6, 42, 29, 12, 75, 39], ⟨279, true, (38209/250000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (38209/250000)⟩, ⟨357, true, (171799/1000000)⟩, ⟨456, true, (94939/500000)⟩, ⟨168, true, (109279/1000000)⟩, ⟨356, true, (152403/1000000)⟩, ⟨346, true, (137937/1000000)⟩, ⟨47, true, (166471/1000000)⟩, ⟨149, true, (99667/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [102, 15, 25, 90, 14, 2, 60], ⟨56, true, (163739/1000000)⟩⟩, ⟨.polynomial 23, [103, 76, 31, 96, 102, 80, 69], ⟨257, true, (135517/1000000)⟩⟩, ⟨.polynomial 61, [52, 74, 79, 34, 20, 78, 62], ⟨157, true, (20221/200000)⟩⟩, ⟨.polynomial 26, [102, 75, 27, 84, 31, 39, 59], ⟨79, true, (138883/1000000)⟩⟩, ⟨.polynomial 28, [10, 38, 80], ⟨14, true, (406309/1000000)⟩⟩, ⟨.polynomial 62, [100, 39, 2], ⟨15, true, (340943/1000000)⟩⟩, ⟨.polynomial 63, [5, 99, 50], ⟨58, true, (6444/15625)⟩⟩, ⟨.polynomial 31, [52, 19, 90], ⟨123, true, (92607/250000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (92607/250000)⟩, ⟨58, true, (6444/15625)⟩, ⟨15, true, (340943/1000000)⟩, ⟨14, true, (406309/1000000)⟩, ⟨79, true, (138883/1000000)⟩, ⟨157, true, (20221/200000)⟩, ⟨257, true, (135517/1000000)⟩, ⟨56, true, (163739/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [99, 98, 10], ⟨245, true, (187939/500000)⟩⟩, ⟨.polynomial 33, [7, 41, 6], ⟨125, true, (436323/1000000)⟩⟩, ⟨.polynomial 35, [8, 10, 46], ⟨259, true, (409577/1000000)⟩⟩, ⟨.polynomial 37, [57, 21, 54], ⟨469, true, (88223/250000)⟩⟩, ⟨.polynomial 64, [6], ⟨13, true, (340943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 18, 109, 111, 108, 14, 92], ⟨567, true, (101881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 18, 13, 112, 40, 100, 92], ⟨468, true, (3291/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 98, 57, 113, 8, 99, 89], ⟨568, true, (161239/1000000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (161239/1000000)⟩, ⟨468, true, (3291/25000)⟩, ⟨567, true, (101881/1000000)⟩, ⟨13, true, (340943/1000000)⟩, ⟨469, true, (88223/250000)⟩, ⟨259, true, (409577/1000000)⟩, ⟨125, true, (436323/1000000)⟩, ⟨245, true, (187939/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨568, true, (161239/1000000)⟩, ⟨468, true, (3291/25000)⟩, ⟨567, true, (101881/1000000)⟩, ⟨13, true, (340943/1000000)⟩, ⟨469, true, (88223/250000)⟩, ⟨259, true, (409577/1000000)⟩, ⟨125, true, (436323/1000000)⟩, ⟨245, true, (187939/500000)⟩, ⟨123, true, (92607/250000)⟩, ⟨15, true, (340943/1000000)⟩, ⟨14, true, (406309/1000000)⟩, ⟨79, true, (138883/1000000)⟩, ⟨157, true, (20221/200000)⟩, ⟨257, true, (135517/1000000)⟩, ⟨56, true, (163739/1000000)⟩, ⟨279, true, (38209/250000)⟩, ⟨357, true, (171799/1000000)⟩, ⟨456, true, (94939/500000)⟩, ⟨168, true, (109279/1000000)⟩, ⟨356, true, (152403/1000000)⟩, ⟨47, true, (166471/1000000)⟩, ⟨149, true, (99667/1000000)⟩, ⟨139, true, (122113/1000000)⟩, ⟨129, true, (101641/1000000)⟩, ⟨138, true, (57029/500000)⟩, ⟨126, true, (77809/500000)⟩, ⟨569, true, (160753/500000)⟩, ⟨146, true, (351629/1000000)⟩, ⟨247, false, (291897/500000)⟩, ⟨37, true, (75493/250000)⟩, ⟨249, true, (141067/200000)⟩, ⟨124, true, (362619/500000)⟩, ⟨127, true, (199701/1000000)⟩, ⟨27, true, (64207/500000)⟩, ⟨17, true, (73419/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨16, true, (74281/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (12944349856339/50200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10141024284377/50200000000000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 31, 33, 37, 43, 45, 46, 48, 49, 50, 53, 55, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 12, 34, 77, 84, 7, 31], ⟨247, true, (363433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 13, 35, 78, 83, 73, 26], ⟨267, true, (101823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 14, 36, 79, 80, 19, 29], ⟨467, true, (150997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 21, 78, 40, 88, 11, 77], ⟨236, true, (3977/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 23, 76, 0, 37, 33, 81], ⟨67, true, (125977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 70, 30, 1, 20, 68, 60], ⟨679, true, (101431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [41, 70, 4, 2, 29, 28, 61], ⟨169, true, (49693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 24, 79, 80, 90, 17, 16], ⟨16, true, (168647/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (168647/1000000)⟩, ⟨169, true, (49693/500000)⟩, ⟨679, true, (101431/1000000)⟩, ⟨67, true, (125977/1000000)⟩, ⟨236, true, (3977/31250)⟩, ⟨467, true, (150997/1000000)⟩, ⟨267, true, (101823/1000000)⟩, ⟨247, true, (363433/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [53, 25, 80, 81, 39, 14], ⟨126, true, (78279/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 26, 81, 82, 39, 14], ⟨269, true, (15027/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 37, 1, 83, 84, 78, 34], ⟨368, true, (47617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 69, 43, 10, 41, 32], ⟨479, true, (23233/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 70, 44, 11, 17, 71, 68], ⟨579, true, (12659/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [41, 10, 11, 86, 44, 45], ⟨126, true, (79153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 18, 4, 87, 58, 35], ⟨146, false, (622649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 3, 78, 84, 80, 42, 8], ⟨167, true, (30939/250000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (30939/250000)⟩, ⟨146, false, (622649/1000000)⟩, ⟨126, true, (79153/500000)⟩, ⟨579, true, (12659/100000)⟩, ⟨479, true, (23233/200000)⟩, ⟨368, true, (47617/500000)⟩, ⟨269, true, (15027/100000)⟩, ⟨126, true, (78279/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 3, 79, 32, 19, 25, 92], ⟨17, true, (82653/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 1, 14, 75, 101, 100, 99], ⟨27, true, (8123/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 2, 15, 76, 77, 74, 44], ⟨579, true, (12713/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 13, 7, 16, 50, 5, 42], ⟨127, true, (212897/1000000)⟩⟩, ⟨.polynomial 40, [18, 4], ⟨124, true, (732429/1000000)⟩⟩, ⟨.polynomial 41, [19, 15], ⟨249, true, (88763/125000)⟩⟩, ⟨.polynomial 42, [102, 14, 87], ⟨13, true, (354647/1000000)⟩⟩, ⟨.polynomial 43, [103, 18, 87], ⟨37, true, (311977/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (311977/1000000)⟩, ⟨13, true, (354647/1000000)⟩, ⟨249, true, (88763/125000)⟩, ⟨124, true, (732429/1000000)⟩, ⟨127, true, (212897/1000000)⟩, ⟨579, true, (12713/100000)⟩, ⟨27, true, (8123/62500)⟩, ⟨17, true, (82653/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [102, 99, 25], ⟨48, true, (7941/25000)⟩⟩, ⟨.polynomial 45, [45, 36, 13], ⟨49, true, (421519/1000000)⟩⟩, ⟨.polynomial 46, [103, 9, 38], ⟨15, true, (359411/1000000)⟩⟩, ⟨.polynomial 47, [41, 102, 27], ⟨58, true, (208989/500000)⟩⟩, ⟨.polynomial 48, [24, 14, 93], ⟨123, true, (37857/100000)⟩⟩, ⟨.polynomial 65, [25, 27, 93], ⟨237, true, (322087/1000000)⟩⟩, ⟨.polynomial 49, [74, 10, 88], ⟨247, false, (285299/500000)⟩⟩, ⟨.polynomial 50, [44, 11, 43], ⟨125, true, (449519/1000000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (449519/1000000)⟩, ⟨247, false, (285299/500000)⟩, ⟨237, true, (322087/1000000)⟩, ⟨123, true, (37857/100000)⟩, ⟨58, true, (208989/500000)⟩, ⟨15, true, (359411/1000000)⟩, ⟨49, true, (421519/1000000)⟩, ⟨48, true, (7941/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨125, true, (449519/1000000)⟩, ⟨247, false, (285299/500000)⟩, ⟨237, true, (322087/1000000)⟩, ⟨123, true, (37857/100000)⟩, ⟨58, true, (208989/500000)⟩, ⟨15, true, (359411/1000000)⟩, ⟨49, true, (421519/1000000)⟩, ⟨48, true, (7941/25000)⟩, ⟨37, true, (311977/1000000)⟩, ⟨13, true, (354647/1000000)⟩, ⟨249, true, (88763/125000)⟩, ⟨124, true, (732429/1000000)⟩, ⟨127, true, (212897/1000000)⟩, ⟨579, true, (12713/100000)⟩, ⟨27, true, (8123/62500)⟩, ⟨17, true, (82653/500000)⟩, ⟨167, true, (30939/250000)⟩, ⟨146, false, (622649/1000000)⟩, ⟨368, true, (47617/500000)⟩, ⟨16, true, (168647/1000000)⟩, ⟨679, true, (101431/1000000)⟩, ⟨236, true, (3977/31250)⟩, ⟨467, true, (150997/1000000)⟩, ⟨267, true, (101823/1000000)⟩, ⟨568, true, (161239/1000000)⟩, ⟨567, true, (101881/1000000)⟩, ⟨245, true, (187939/500000)⟩, ⟨157, true, (20221/200000)⟩, ⟨257, true, (135517/1000000)⟩, ⟨56, true, (163739/1000000)⟩, ⟨279, true, (38209/250000)⟩, ⟨149, true, (99667/1000000)⟩, ⟨129, true, (101641/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (12944349856339/50200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 26, 28, 29, 30, 32, 34, 39, 44, 45, 46, 47, 53, 55, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [68, 67, 24], ⟨258, true, (347239/1000000)⟩⟩, ⟨.polynomial 52, [29, 31, 14], ⟨259, true, (415483/1000000)⟩⟩, ⟨.polynomial 53, [57, 24, 18], ⟨146, true, (367753/1000000)⟩⟩, ⟨.polynomial 54, [30, 28, 19], ⟨156, true, (163371/500000)⟩⟩, ⟨.polynomial 55, [29, 17, 24], ⟨569, true, (165221/500000)⟩⟩, ⟨.polynomial 1, [85, 37, 84, 15, 46], ⟨29, true, (53849/500000)⟩⟩, ⟨.polynomial 3, [75, 4, 16, 74, 48], ⟨269, true, (151709/1000000)⟩⟩, ⟨.polynomial 56, [18, 30, 76, 19, 8], ⟨126, true, (165401/1000000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (165401/1000000)⟩, ⟨269, true, (151709/1000000)⟩, ⟨29, true, (53849/500000)⟩, ⟨569, true, (165221/500000)⟩, ⟨156, true, (163371/500000)⟩, ⟨146, true, (367753/1000000)⟩, ⟨259, true, (415483/1000000)⟩, ⟨258, true, (347239/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [11, 73, 78, 74, 53], ⟨138, true, (116751/1000000)⟩⟩, ⟨.polynomial 7, [88, 40, 81, 20, 57], ⟨129, true, (10277/100000)⟩⟩, ⟨.polynomial 8, [19, 63, 82, 74, 57], ⟨139, true, (124943/1000000)⟩⟩, ⟨.polynomial 9, [21, 64, 1, 67, 49], ⟨149, true, (25099/250000)⟩⟩, ⟨.polynomial 57, [38, 27, 71, 26, 23, 85, 51], ⟨47, true, (177807/1000000)⟩⟩, ⟨.polynomial 12, [79, 84, 10, 88, 75, 20, 59], ⟨346, true, (70113/500000)⟩⟩, ⟨.polynomial 58, [78, 85, 10, 89, 76, 18, 60], ⟨356, true, (157689/1000000)⟩⟩, ⟨.polynomial 59, [77, 14, 33, 15, 6, 83, 59], ⟨168, true, (114159/1000000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (114159/1000000)⟩, ⟨356, true, (157689/1000000)⟩, ⟨346, true, (70113/500000)⟩, ⟨47, true, (177807/1000000)⟩, ⟨149, true, (25099/250000)⟩, ⟨139, true, (124943/1000000)⟩, ⟨129, true, (10277/100000)⟩, ⟨138, true, (116751/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 17, [45, 7, 87, 80, 20, 78, 65], ⟨568, true, (10177/62500)⟩⟩, ⟨.polynomial 18, [43, 79, 85, 83, 86, 81, 60], ⟨456, true, (191341/1000000)⟩⟩, ⟨.polynomial 20, [95, 73, 91, 84, 26, 77, 66], ⟨357, true, (542/3125)⟩⟩, ⟨.polynomial 60, [42, 7, 39, 30, 12, 74, 36], ⟨279, true, (158391/1000000)⟩⟩, ⟨.polynomial 22, [100, 15, 26, 88, 14, 2, 60], ⟨56, true, (8671/50000)⟩⟩, ⟨.polynomial 23, [101, 48, 32, 94, 100, 79, 69], ⟨257, true, (8713/62500)⟩⟩, ⟨.polynomial 61, [48, 74, 78, 34, 20, 77, 62], ⟨157, true, (26639/250000)⟩⟩, ⟨.polynomial 26, [100, 75, 28, 83, 32, 36, 59], ⟨79, true, (14687/100000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (14687/100000)⟩, ⟨157, true, (26639/250000)⟩, ⟨257, true, (8713/62500)⟩, ⟨56, true, (8671/50000)⟩, ⟨279, true, (158391/1000000)⟩, ⟨357, true, (542/3125)⟩, ⟨456, true, (191341/1000000)⟩, ⟨568, true, (10177/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [11, 39, 79], ⟨14, true, (436113/1000000)⟩⟩, ⟨.polynomial 62, [98, 40, 2], ⟨15, true, (182431/500000)⟩⟩, ⟨.polynomial 63, [5, 97, 9], ⟨58, true, (107313/250000)⟩⟩, ⟨.polynomial 31, [48, 19, 89], ⟨123, true, (77133/200000)⟩⟩, ⟨.polynomial 32, [97, 96, 10], ⟨245, true, (377341/1000000)⟩⟩, ⟨.polynomial 66, [70, 98, 21], ⟨146, false, (309047/500000)⟩⟩, ⟨.polynomial 35, [8, 10, 43], ⟨259, true, (424929/1000000)⟩⟩, ⟨.polynomial 67, [33, 32], ⟨234, true, (35609/250000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (35609/250000)⟩, ⟨259, true, (424929/1000000)⟩, ⟨146, false, (309047/500000)⟩, ⟨245, true, (377341/1000000)⟩, ⟨123, true, (77133/200000)⟩, ⟨58, true, (107313/250000)⟩, ⟨15, true, (182431/500000)⟩, ⟨14, true, (436113/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [6], ⟨13, true, (182431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 19, 107, 109, 106, 14, 91], ⟨567, true, (51033/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 19, 13, 110, 41, 99, 91], ⟨468, true, (66707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 97, 54, 111, 8, 98, 89], ⟨568, true, (163611/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [83, 13, 51, 109, 116, 7, 47], ⟨247, true, (91881/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 14, 52, 110, 115, 105, 29], ⟨267, true, (51601/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [85, 15, 53, 111, 112, 20, 35], ⟨467, true, (156347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 23, 110, 58, 120, 11, 109], ⟨236, true, (64573/500000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (64573/500000)⟩, ⟨467, true, (156347/1000000)⟩, ⟨267, true, (51601/500000)⟩, ⟨247, true, (91881/250000)⟩, ⟨568, true, (163611/1000000)⟩, ⟨468, true, (66707/500000)⟩, ⟨567, true, (51033/500000)⟩, ⟨13, true, (182431/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (64573/500000)⟩, ⟨467, true, (156347/1000000)⟩, ⟨267, true, (51601/500000)⟩, ⟨247, true, (91881/250000)⟩, ⟨568, true, (163611/1000000)⟩, ⟨468, true, (66707/500000)⟩, ⟨567, true, (51033/500000)⟩, ⟨13, true, (182431/500000)⟩, ⟨234, true, (35609/250000)⟩, ⟨259, true, (424929/1000000)⟩, ⟨146, false, (309047/500000)⟩, ⟨245, true, (377341/1000000)⟩, ⟨15, true, (182431/500000)⟩, ⟨14, true, (436113/1000000)⟩, ⟨79, true, (14687/100000)⟩, ⟨157, true, (26639/250000)⟩, ⟨257, true, (8713/62500)⟩, ⟨56, true, (8671/50000)⟩, ⟨279, true, (158391/1000000)⟩, ⟨357, true, (542/3125)⟩, ⟨456, true, (191341/1000000)⟩, ⟨356, true, (157689/1000000)⟩, ⟨47, true, (177807/1000000)⟩, ⟨149, true, (25099/250000)⟩, ⟨139, true, (124943/1000000)⟩, ⟨129, true, (10277/100000)⟩, ⟨138, true, (116751/1000000)⟩, ⟨126, true, (165401/1000000)⟩, ⟨569, true, (165221/500000)⟩, ⟨146, true, (367753/1000000)⟩, ⟨247, false, (285299/500000)⟩, ⟨37, true, (311977/1000000)⟩, ⟨249, true, (88763/125000)⟩, ⟨124, true, (732429/1000000)⟩, ⟨127, true, (212897/1000000)⟩, ⟨27, true, (8123/62500)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 35, 37, 41, 48, 50, 51, 52, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [47, 21, 69, 0, 35, 31, 74], ⟨67, true, (127787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 65, 28, 1, 19, 63, 56], ⟨679, true, (51107/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [38, 65, 4, 2, 27, 26, 57], ⟨169, true, (100127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [48, 23, 72, 73, 83, 16, 15], ⟨16, true, (175887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 33, 31, 74, 75, 70, 30], ⟨368, true, (597/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [49, 62, 39, 8, 13, 72], ⟨347, true, (12737/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [50, 63, 40, 9, 38, 29], ⟨479, true, (58721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 64, 41, 10, 16, 65, 63], ⟨579, true, (128219/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (128219/1000000)⟩, ⟨479, true, (58721/500000)⟩, ⟨347, true, (12737/62500)⟩, ⟨368, true, (597/6250)⟩, ⟨16, true, (175887/1000000)⟩, ⟨169, true, (100127/1000000)⟩, ⟨679, true, (51107/500000)⟩, ⟨67, true, (127787/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [38, 9, 10, 78, 41, 42], ⟨126, true, (167171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 2, 71, 3, 73, 38, 6], ⟨167, true, (125773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 2, 72, 29, 17, 22, 83], ⟨17, true, (172869/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [21, 1, 12, 68, 92, 91, 90], ⟨27, true, (4089/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 2, 13, 69, 70, 68, 40], ⟨579, true, (64363/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [50, 11, 6, 14, 46, 4, 38], ⟨127, true, (108677/500000)⟩⟩, ⟨.polynomial 40, [16, 4], ⟨124, true, (29433/40000)⟩⟩, ⟨.polynomial 41, [17, 13], ⟨249, true, (356133/500000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (356133/500000)⟩, ⟨124, true, (29433/40000)⟩, ⟨127, true, (108677/500000)⟩, ⟨579, true, (64363/500000)⟩, ⟨27, true, (4089/31250)⟩, ⟨17, true, (172869/1000000)⟩, ⟨167, true, (125773/1000000)⟩, ⟨126, true, (167171/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [93, 15, 79], ⟨37, true, (313787/1000000)⟩⟩, ⟨.polynomial 44, [92, 89, 22], ⟨48, true, (159707/500000)⟩⟩, ⟨.polynomial 45, [40, 32, 11], ⟨49, true, (442119/1000000)⟩⟩, ⟨.polynomial 46, [93, 8, 34], ⟨15, true, (14897/40000)⟩⟩, ⟨.polynomial 47, [37, 92, 24], ⟨58, true, (430031/1000000)⟩⟩, ⟨.polynomial 48, [21, 12, 85], ⟨123, true, (389317/1000000)⟩⟩, ⟨.polynomial 65, [22, 24, 85], ⟨237, true, (81337/250000)⟩⟩, ⟨.polynomial 68, [67, 93, 14], ⟨146, false, (154081/250000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (154081/250000)⟩, ⟨237, true, (81337/250000)⟩, ⟨123, true, (389317/1000000)⟩, ⟨58, true, (430031/1000000)⟩, ⟨15, true, (14897/40000)⟩, ⟨49, true, (442119/1000000)⟩, ⟨48, true, (159707/500000)⟩, ⟨37, true, (313787/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [68, 10, 81], ⟨247, false, (566141/1000000)⟩⟩, ⟨.polynomial 50, [41, 11, 40], ⟨125, true, (231659/500000)⟩⟩, ⟨.polynomial 51, [95, 94, 30], ⟨258, true, (349611/1000000)⟩⟩, ⟨.polynomial 52, [43, 45, 14], ⟨259, true, (17061/40000)⟩⟩, ⟨.polynomial 53, [85, 29, 18], ⟨146, true, (4689/12500)⟩⟩, ⟨.polynomial 54, [44, 35, 19], ⟨156, true, (66879/200000)⟩⟩, ⟨.polynomial 55, [36, 17, 28], ⟨569, true, (166503/500000)⟩⟩, ⟨.polynomial 1, [112, 56, 111, 15, 75], ⟨29, true, (108287/1000000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (108287/1000000)⟩, ⟨569, true, (166503/500000)⟩, ⟨156, true, (66879/200000)⟩, ⟨146, true, (4689/12500)⟩, ⟨259, true, (17061/40000)⟩, ⟨258, true, (349611/1000000)⟩, ⟨125, true, (231659/500000)⟩, ⟨247, false, (566141/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨29, true, (108287/1000000)⟩, ⟨569, true, (166503/500000)⟩, ⟨156, true, (66879/200000)⟩, ⟨146, true, (4689/12500)⟩, ⟨259, true, (17061/40000)⟩, ⟨258, true, (349611/1000000)⟩, ⟨125, true, (231659/500000)⟩, ⟨247, false, (566141/1000000)⟩, ⟨146, false, (154081/250000)⟩, ⟨237, true, (81337/250000)⟩, ⟨123, true, (389317/1000000)⟩, ⟨58, true, (430031/1000000)⟩, ⟨15, true, (14897/40000)⟩, ⟨49, true, (442119/1000000)⟩, ⟨48, true, (159707/500000)⟩, ⟨37, true, (313787/1000000)⟩, ⟨249, true, (356133/500000)⟩, ⟨124, true, (29433/40000)⟩, ⟨127, true, (108677/500000)⟩, ⟨579, true, (64363/500000)⟩, ⟨27, true, (4089/31250)⟩, ⟨17, true, (172869/1000000)⟩, ⟨368, true, (597/6250)⟩, ⟨16, true, (175887/1000000)⟩, ⟨679, true, (51107/500000)⟩, ⟨236, true, (64573/500000)⟩, ⟨467, true, (156347/1000000)⟩, ⟨267, true, (51601/500000)⟩, ⟨247, true, (91881/250000)⟩, ⟨13, true, (182431/500000)⟩, ⟨245, true, (377341/1000000)⟩, ⟨157, true, (26639/250000)⟩, ⟨56, true, (8671/50000)⟩, ⟨279, true, (158391/1000000)⟩, ⟨149, true, (25099/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28, 30, 32, 33, 34, 35, 39, 43, 47, 49, 50, 55, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [17, 27, 68, 18, 7], ⟨126, true, (84919/500000)⟩⟩, ⟨.polynomial 69, [69, 34, 17, 28, 8], ⟨269, true, (77929/500000)⟩⟩, ⟨.polynomial 5, [12, 66, 71, 67, 48], ⟨138, true, (23653/200000)⟩⟩, ⟨.polynomial 6, [31, 37, 19, 58, 45], ⟨479, true, (117671/1000000)⟩⟩, ⟨.polynomial 7, [82, 38, 75, 21, 53], ⟨129, true, (103279/1000000)⟩⟩, ⟨.polynomial 8, [34, 59, 76, 68, 53], ⟨139, true, (63191/500000)⟩⟩, ⟨.polynomial 9, [22, 60, 1, 62, 45], ⟨149, true, (50363/500000)⟩⟩, ⟨.polynomial 57, [37, 28, 66, 27, 24, 79, 47], ⟨47, true, (36417/200000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (36417/200000)⟩, ⟨149, true, (50363/500000)⟩, ⟨139, true, (63191/500000)⟩, ⟨129, true, (103279/1000000)⟩, ⟨479, true, (117671/1000000)⟩, ⟨138, true, (23653/200000)⟩, ⟨269, true, (77929/500000)⟩, ⟨126, true, (84919/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [73, 78, 11, 82, 70, 22, 55], ⟨346, true, (28271/200000)⟩⟩, ⟨.polynomial 58, [72, 79, 11, 83, 71, 20, 56], ⟨356, true, (160123/1000000)⟩⟩, ⟨.polynomial 59, [72, 15, 32, 16, 7, 77, 55], ⟨168, true, (1457/12500)⟩⟩, ⟨.polynomial 17, [43, 8, 81, 74, 22, 73, 61], ⟨568, true, (166641/1000000)⟩⟩, ⟨.polynomial 18, [42, 74, 79, 77, 80, 75, 56], ⟨456, true, (191547/1000000)⟩⟩, ⟨.polynomial 20, [89, 68, 85, 78, 28, 72, 62], ⟨357, true, (173737/1000000)⟩⟩, ⟨.polynomial 60, [41, 7, 38, 31, 12, 69, 22], ⟨279, true, (162417/1000000)⟩⟩, ⟨.polynomial 22, [94, 16, 28, 82, 15, 2, 56], ⟨56, true, (7063/40000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (7063/40000)⟩, ⟨279, true, (162417/1000000)⟩, ⟨357, true, (173737/1000000)⟩, ⟨456, true, (191547/1000000)⟩, ⟨568, true, (166641/1000000)⟩, ⟨168, true, (1457/12500)⟩, ⟨356, true, (160123/1000000)⟩, ⟨346, true, (28271/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [95, 47, 33, 88, 94, 74, 65], ⟨257, true, (17731/125000)⟩⟩, ⟨.polynomial 61, [47, 70, 73, 35, 21, 72, 58], ⟨157, true, (27089/250000)⟩⟩, ⟨.polynomial 26, [94, 71, 30, 78, 47, 37, 55], ⟨79, true, (150397/1000000)⟩⟩, ⟨.polynomial 28, [11, 40, 74], ⟨14, true, (223977/500000)⟩⟩, ⟨.polynomial 62, [92, 41, 2], ⟨15, true, (14969/40000)⟩⟩, ⟨.polynomial 63, [5, 91, 9], ⟨58, true, (54527/125000)⟩⟩, ⟨.polynomial 31, [47, 21, 84], ⟨123, true, (24499/62500)⟩⟩, ⟨.polynomial 32, [91, 90, 10], ⟨245, true, (377547/1000000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (377547/1000000)⟩, ⟨123, true, (24499/62500)⟩, ⟨58, true, (54527/125000)⟩, ⟨15, true, (14969/40000)⟩, ⟨14, true, (223977/500000)⟩, ⟨79, true, (150397/1000000)⟩, ⟨157, true, (27089/250000)⟩, ⟨257, true, (17731/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [66, 92, 23], ⟨146, false, (613657/1000000)⟩⟩, ⟨.polynomial 34, [92, 91, 13], ⟨258, true, (352641/1000000)⟩⟩, ⟨.polynomial 35, [9, 11, 45], ⟨259, true, (432991/1000000)⟩⟩, ⟨.polynomial 37, [53, 23, 51], ⟨469, true, (47029/125000)⟩⟩, ⟨.polynomial 67, [37, 35], ⟨234, true, (9081/62500)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (14969/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 21, 103, 105, 102, 16, 88], ⟨567, true, (1021/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 21, 15, 106, 45, 95, 88], ⟨468, true, (67181/500000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (67181/500000)⟩, ⟨567, true, (1021/10000)⟩, ⟨13, true, (14969/40000)⟩, ⟨234, true, (9081/62500)⟩, ⟨469, true, (47029/125000)⟩, ⟨259, true, (432991/1000000)⟩, ⟨258, true, (352641/1000000)⟩, ⟨146, false, (613657/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 14, 53, 104, 111, 8, 49], ⟨247, true, (369183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 15, 54, 105, 110, 100, 32], ⟨267, true, (103827/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [82, 16, 55, 106, 107, 21, 37], ⟨467, true, (79283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [82, 24, 105, 58, 115, 12, 104], ⟨236, true, (64963/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [81, 26, 103, 0, 56, 51, 108], ⟨67, true, (128317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 99, 36, 1, 22, 97, 90], ⟨679, true, (102781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [73, 99, 4, 2, 33, 32, 91], ⟨169, true, (20099/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 26, 106, 107, 117, 19, 18], ⟨16, true, (35749/200000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (35749/200000)⟩, ⟨169, true, (20099/200000)⟩, ⟨679, true, (102781/1000000)⟩, ⟨67, true, (128317/1000000)⟩, ⟨236, true, (64963/500000)⟩, ⟨467, true, (79283/500000)⟩, ⟨267, true, (103827/1000000)⟩, ⟨247, true, (369183/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨16, true, (35749/200000)⟩, ⟨169, true, (20099/200000)⟩, ⟨679, true, (102781/1000000)⟩, ⟨67, true, (128317/1000000)⟩, ⟨236, true, (64963/500000)⟩, ⟨467, true, (79283/500000)⟩, ⟨267, true, (103827/1000000)⟩, ⟨247, true, (369183/1000000)⟩, ⟨468, true, (67181/500000)⟩, ⟨567, true, (1021/10000)⟩, ⟨13, true, (14969/40000)⟩, ⟨234, true, (9081/62500)⟩, ⟨469, true, (47029/125000)⟩, ⟨259, true, (432991/1000000)⟩, ⟨258, true, (352641/1000000)⟩, ⟨146, false, (613657/1000000)⟩, ⟨245, true, (377547/1000000)⟩, ⟨58, true, (54527/125000)⟩, ⟨15, true, (14969/40000)⟩, ⟨79, true, (150397/1000000)⟩, ⟨157, true, (27089/250000)⟩, ⟨257, true, (17731/125000)⟩, ⟨56, true, (7063/40000)⟩, ⟨279, true, (162417/1000000)⟩, ⟨357, true, (173737/1000000)⟩, ⟨47, true, (36417/200000)⟩, ⟨149, true, (50363/500000)⟩, ⟨129, true, (103279/1000000)⟩, ⟨138, true, (23653/200000)⟩, ⟨126, true, (84919/500000)⟩, ⟨569, true, (166503/500000)⟩, ⟨146, true, (4689/12500)⟩, ⟨247, false, (566141/1000000)⟩, ⟨249, true, (356133/500000)⟩, ⟨124, true, (29433/40000)⟩, ⟨127, true, (108677/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 32, 33, 35, 37, 39, 41, 43, 47, 56, 57, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 31, 29, 69, 70, 65, 28], ⟨368, true, (299/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [44, 57, 36, 8, 44], ⟨127, false, (51789/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [45, 58, 37, 9, 13, 68], ⟨347, true, (204947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [46, 59, 38, 10, 36, 29], ⟨479, true, (59/500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 60, 39, 11, 17, 61, 59], ⟨579, true, (64537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [37, 10, 11, 74, 39, 40], ⟨126, true, (3413/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 11, 12, 75, 39, 29], ⟨269, true, (31461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 19, 0, 76, 49], ⟨469, false, (62619/100000)⟩⟩]
def state32 : List Endpoint := [⟨469, false, (62619/100000)⟩, ⟨269, true, (31461/200000)⟩, ⟨126, true, (3413/20000)⟩, ⟨579, true, (64537/500000)⟩, ⟨479, true, (59/500)⟩, ⟨347, true, (204947/1000000)⟩, ⟨127, false, (51789/125000)⟩, ⟨368, true, (299/3125)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 4, 69, 5, 71, 39, 9], ⟨167, true, (63353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 4, 70, 33, 19, 27, 81], ⟨17, true, (175939/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 15, 66, 90, 89, 88], ⟨27, true, (32851/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 16, 67, 68, 66, 41], ⟨579, true, (129373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 14, 8, 17, 46, 6, 39], ⟨127, true, (109899/500000)⟩⟩, ⟨.polynomial 40, [19, 4], ⟨124, true, (737383/1000000)⟩⟩, ⟨.polynomial 41, [20, 16], ⟨249, true, (356729/500000)⟩⟩, ⟨.polynomial 43, [91, 18, 77], ⟨37, true, (314317/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (314317/1000000)⟩, ⟨249, true, (356729/500000)⟩, ⟨124, true, (737383/1000000)⟩, ⟨127, true, (109899/500000)⟩, ⟨579, true, (129373/1000000)⟩, ⟨27, true, (32851/250000)⟩, ⟨17, true, (175939/1000000)⟩, ⟨167, true, (63353/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [90, 87, 24], ⟨48, true, (160181/500000)⟩⟩, ⟨.polynomial 45, [42, 36, 13], ⟨49, true, (225241/500000)⟩⟩, ⟨.polynomial 46, [91, 8, 38], ⟨15, true, (75459/200000)⟩⟩, ⟨.polynomial 48, [23, 13, 82], ⟨123, true, (49197/125000)⟩⟩, ⟨.polynomial 65, [24, 26, 82], ⟨237, true, (326753/1000000)⟩⟩, ⟨.polynomial 68, [64, 90, 15], ⟨146, false, (122569/200000)⟩⟩, ⟨.polynomial 49, [65, 9, 78], ⟨247, false, (563697/1000000)⟩⟩, ⟨.polynomial 50, [44, 10, 43], ⟨125, true, (235001/500000)⟩⟩]
def state34 : List Endpoint := [⟨125, true, (235001/500000)⟩, ⟨247, false, (563697/1000000)⟩, ⟨146, false, (122569/200000)⟩, ⟨237, true, (326753/1000000)⟩, ⟨123, true, (49197/125000)⟩, ⟨15, true, (75459/200000)⟩, ⟨49, true, (225241/500000)⟩, ⟨48, true, (160181/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [45, 47, 12], ⟨259, true, (216819/500000)⟩⟩, ⟨.polynomial 53, [81, 30, 16], ⟨146, true, (11821/31250)⟩⟩, ⟨.polynomial 54, [46, 35, 17], ⟨156, true, (168581/500000)⟩⟩, ⟨.polynomial 55, [36, 15, 29], ⟨569, true, (167127/500000)⟩⟩, ⟨.polynomial 1, [108, 55, 107, 13, 71], ⟨29, true, (3393/31250)⟩⟩, ⟨.polynomial 56, [15, 35, 98, 16, 6], ⟨126, true, (2151/12500)⟩⟩, ⟨.polynomial 69, [99, 53, 15, 36, 7], ⟨269, true, (158207/1000000)⟩⟩, ⟨.polynomial 5, [11, 96, 101, 97, 78], ⟨138, true, (23773/200000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (23773/200000)⟩, ⟨269, true, (158207/1000000)⟩, ⟨126, true, (2151/12500)⟩, ⟨29, true, (3393/31250)⟩, ⟨569, true, (167127/500000)⟩, ⟨156, true, (168581/500000)⟩, ⟨146, true, (11821/31250)⟩, ⟨259, true, (216819/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 7, [111, 58, 104, 18, 82], ⟨129, true, (103513/1000000)⟩⟩, ⟨.polynomial 8, [43, 88, 105, 97, 82], ⟨139, true, (63851/500000)⟩⟩, ⟨.polynomial 70, [41, 88, 57, 90, 32], ⟨479, true, (119327/1000000)⟩⟩, ⟨.polynomial 9, [20, 90, 2, 92, 75], ⟨149, true, (50451/500000)⟩⟩, ⟨.polynomial 57, [52, 26, 96, 25, 22, 109, 77], ⟨47, true, (45949/250000)⟩⟩, ⟨.polynomial 12, [103, 108, 11, 112, 100, 20, 85], ⟨346, true, (70931/500000)⟩⟩, ⟨.polynomial 58, [102, 109, 11, 113, 101, 55, 86], ⟨356, true, (40307/250000)⟩⟩, ⟨.polynomial 59, [102, 53, 38, 15, 7, 107, 85], ⟨168, true, (29489/250000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (29489/250000)⟩, ⟨356, true, (40307/250000)⟩, ⟨346, true, (70931/500000)⟩, ⟨47, true, (45949/250000)⟩, ⟨149, true, (50451/500000)⟩, ⟨479, true, (119327/1000000)⟩, ⟨139, true, (63851/500000)⟩, ⟨129, true, (103513/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨168, true, (29489/250000)⟩, ⟨356, true, (40307/250000)⟩, ⟨346, true, (70931/500000)⟩, ⟨47, true, (45949/250000)⟩, ⟨149, true, (50451/500000)⟩, ⟨479, true, (119327/1000000)⟩, ⟨139, true, (63851/500000)⟩, ⟨129, true, (103513/1000000)⟩, ⟨138, true, (23773/200000)⟩, ⟨269, true, (158207/1000000)⟩, ⟨126, true, (2151/12500)⟩, ⟨29, true, (3393/31250)⟩, ⟨569, true, (167127/500000)⟩, ⟨146, true, (11821/31250)⟩, ⟨259, true, (216819/500000)⟩, ⟨247, false, (563697/1000000)⟩, ⟨146, false, (122569/200000)⟩, ⟨237, true, (326753/1000000)⟩, ⟨15, true, (75459/200000)⟩, ⟨49, true, (225241/500000)⟩, ⟨48, true, (160181/500000)⟩, ⟨37, true, (314317/1000000)⟩, ⟨249, true, (356729/500000)⟩, ⟨124, true, (737383/1000000)⟩, ⟨127, true, (109899/500000)⟩, ⟨579, true, (129373/1000000)⟩, ⟨27, true, (32851/250000)⟩, ⟨17, true, (175939/1000000)⟩, ⟨16, true, (35749/200000)⟩, ⟨679, true, (102781/1000000)⟩, ⟨236, true, (64963/500000)⟩, ⟨467, true, (79283/500000)⟩, ⟨267, true, (103827/1000000)⟩, ⟨13, true, (14969/40000)⟩, ⟨245, true, (377547/1000000)⟩, ⟨58, true, (54527/125000)⟩, ⟨157, true, (27089/250000)⟩, ⟨56, true, (7063/40000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 40, 42, 44, 45, 46, 50, 56, 57, 60, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 17, [37, 8, 73, 66, 35, 65, 53], ⟨568, true, (84119/500000)⟩⟩, ⟨.polynomial 18, [35, 66, 71, 69, 72, 67, 48], ⟨456, true, (23947/125000)⟩⟩, ⟨.polynomial 20, [81, 60, 77, 70, 23, 64, 54], ⟨357, true, (2716/15625)⟩⟩, ⟨.polynomial 60, [35, 7, 32, 26, 12, 61, 19], ⟨279, true, (16477/100000)⟩⟩, ⟨.polynomial 22, [86, 16, 23, 74, 15, 2, 48], ⟨56, true, (177927/1000000)⟩⟩, ⟨.polynomial 23, [87, 41, 28, 80, 86, 66, 57], ⟨257, true, (142707/1000000)⟩⟩, ⟨.polynomial 61, [40, 62, 65, 30, 20, 64, 50], ⟨157, true, (109391/1000000)⟩⟩, ⟨.polynomial 26, [86, 63, 25, 70, 40, 32, 47], ⟨79, true, (30513/200000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (30513/200000)⟩, ⟨157, true, (109391/1000000)⟩, ⟨257, true, (142707/1000000)⟩, ⟨56, true, (177927/1000000)⟩, ⟨279, true, (16477/100000)⟩, ⟨357, true, (2716/15625)⟩, ⟨456, true, (23947/125000)⟩, ⟨568, true, (84119/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [11, 35, 66], ⟨14, true, (90547/200000)⟩⟩, ⟨.polynomial 71, [12, 1, 14], ⟨49, true, (56961/125000)⟩⟩, ⟨.polynomial 62, [85, 37, 3], ⟨15, true, (37833/100000)⟩⟩, ⟨.polynomial 63, [6, 84, 10], ⟨58, true, (87833/200000)⟩⟩, ⟨.polynomial 31, [42, 22, 77], ⟨123, true, (197503/500000)⟩⟩, ⟨.polynomial 32, [84, 83, 11], ⟨245, true, (47197/125000)⟩⟩, ⟨.polynomial 66, [59, 85, 24], ⟨146, false, (122283/200000)⟩⟩, ⟨.polynomial 34, [85, 84, 14], ⟨258, true, (177119/500000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (177119/500000)⟩, ⟨146, false, (122283/200000)⟩, ⟨245, true, (47197/125000)⟩, ⟨123, true, (197503/500000)⟩, ⟨58, true, (87833/200000)⟩, ⟨15, true, (37833/100000)⟩, ⟨49, true, (56961/125000)⟩, ⟨14, true, (90547/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 35, [10, 12, 41], ⟨259, true, (8737/20000)⟩⟩, ⟨.polynomial 37, [48, 22, 46], ⟨469, true, (190337/500000)⟩⟩, ⟨.polynomial 67, [35, 33], ⟨234, true, (9169/62500)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (37833/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 22, 96, 98, 95, 17, 81], ⟨567, true, (10211/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 22, 16, 99, 41, 88, 81], ⟨468, true, (67411/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 15, 49, 97, 104, 8, 45], ⟨247, true, (369869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 16, 50, 98, 103, 93, 33], ⟨267, true, (104143/1000000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (104143/1000000)⟩, ⟨247, true, (369869/1000000)⟩, ⟨468, true, (67411/500000)⟩, ⟨567, true, (10211/100000)⟩, ⟨13, true, (37833/100000)⟩, ⟨234, true, (9169/62500)⟩, ⟨469, true, (190337/500000)⟩, ⟨259, true, (8737/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 17, 51, 99, 100, 22, 37], ⟨467, true, (39869/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 25, 98, 53, 108, 12, 97], ⟨236, true, (1303/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [74, 27, 96, 0, 52, 47, 101], ⟨67, true, (128557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 92, 37, 1, 23, 90, 83], ⟨679, true, (103113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [66, 92, 4, 2, 35, 34, 84], ⟨169, true, (100783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 27, 99, 100, 110, 20, 18], ⟨16, true, (179943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 43, 40, 101, 102, 97, 38], ⟨368, true, (1496/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [76, 89, 55, 8, 76], ⟨127, false, (206813/500000)⟩⟩]
def state40 : List Endpoint := [⟨127, false, (206813/500000)⟩, ⟨368, true, (1496/15625)⟩, ⟨16, true, (179943/1000000)⟩, ⟨169, true, (100783/1000000)⟩, ⟨679, true, (103113/1000000)⟩, ⟨67, true, (128557/1000000)⟩, ⟨236, true, (1303/10000)⟩, ⟨467, true, (39869/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, false, (206813/500000)⟩, ⟨368, true, (1496/15625)⟩, ⟨16, true, (179943/1000000)⟩, ⟨169, true, (100783/1000000)⟩, ⟨679, true, (103113/1000000)⟩, ⟨67, true, (128557/1000000)⟩, ⟨236, true, (1303/10000)⟩, ⟨467, true, (39869/250000)⟩, ⟨267, true, (104143/1000000)⟩, ⟨247, true, (369869/1000000)⟩, ⟨468, true, (67411/500000)⟩, ⟨567, true, (10211/100000)⟩, ⟨13, true, (37833/100000)⟩, ⟨234, true, (9169/62500)⟩, ⟨469, true, (190337/500000)⟩, ⟨259, true, (8737/20000)⟩, ⟨258, true, (177119/500000)⟩, ⟨146, false, (122283/200000)⟩, ⟨245, true, (47197/125000)⟩, ⟨58, true, (87833/200000)⟩, ⟨15, true, (37833/100000)⟩, ⟨49, true, (56961/125000)⟩, ⟨157, true, (109391/1000000)⟩, ⟨257, true, (142707/1000000)⟩, ⟨56, true, (177927/1000000)⟩, ⟨279, true, (16477/100000)⟩, ⟨357, true, (2716/15625)⟩, ⟨149, true, (50451/500000)⟩, ⟨479, true, (119327/1000000)⟩, ⟨129, true, (103513/1000000)⟩, ⟨569, true, (167127/500000)⟩, ⟨146, true, (11821/31250)⟩, ⟨247, false, (563697/1000000)⟩, ⟨249, true, (356729/500000)⟩, ⟨124, true, (737383/1000000)⟩, ⟨127, true, (109899/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 29, 36, 37, 39, 44, 45, 47, 54, 55, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [43, 56, 35, 9, 13, 66], ⟨347, true, (205449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 57, 36, 10, 16, 58, 56], ⟨579, true, (32371/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [34, 9, 10, 71, 36, 37], ⟨126, true, (86247/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [35, 10, 11, 72, 36, 28], ⟨269, true, (31799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [46, 18, 0, 73, 46], ⟨469, false, (1249/2000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 33, 66, 4, 68, 36, 8], ⟨167, true, (63569/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 4, 67, 32, 18, 26, 78], ⟨17, true, (35461/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [24, 1, 14, 63, 87, 86, 85], ⟨27, true, (32919/250000)⟩⟩]
def state41 : List Endpoint := [⟨27, true, (32919/250000)⟩, ⟨17, true, (35461/200000)⟩, ⟨167, true, (63569/500000)⟩, ⟨469, false, (1249/2000)⟩, ⟨269, true, (31799/200000)⟩, ⟨126, true, (86247/500000)⟩, ⟨579, true, (32371/250000)⟩, ⟨347, true, (205449/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 2, 15, 64, 65, 63, 38], ⟨579, true, (4053/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 37, 16, 43, 6, 38], ⟨127, true, (221353/1000000)⟩⟩, ⟨.polynomial 40, [18, 4], ⟨124, true, (738131/1000000)⟩⟩, ⟨.polynomial 41, [19, 15], ⟨249, true, (357053/500000)⟩⟩, ⟨.polynomial 43, [88, 17, 74], ⟨37, true, (314557/1000000)⟩⟩, ⟨.polynomial 44, [87, 84, 23], ⟨48, true, (160411/500000)⟩⟩, ⟨.polynomial 46, [87, 7, 36], ⟨15, true, (23731/62500)⟩⟩, ⟨.polynomial 48, [21, 12, 78], ⟨123, true, (197897/500000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (197897/500000)⟩, ⟨15, true, (23731/62500)⟩, ⟨48, true, (160411/500000)⟩, ⟨37, true, (314557/1000000)⟩, ⟨249, true, (357053/500000)⟩, ⟨124, true, (738131/1000000)⟩, ⟨127, true, (221353/1000000)⟩, ⟨579, true, (4053/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [22, 24, 78], ⟨237, true, (327443/1000000)⟩⟩, ⟨.polynomial 68, [60, 86, 14], ⟨146, false, (611001/1000000)⟩⟩, ⟨.polynomial 49, [61, 8, 74], ⟨247, false, (281071/500000)⟩⟩, ⟨.polynomial 50, [42, 9, 41], ⟨125, true, (473451/1000000)⟩⟩, ⟨.polynomial 52, [43, 45, 11], ⟨259, true, (437173/1000000)⟩⟩, ⟨.polynomial 53, [77, 28, 15], ⟨146, true, (189807/500000)⟩⟩, ⟨.polynomial 54, [44, 33, 16], ⟨156, true, (338639/1000000)⟩⟩, ⟨.polynomial 55, [34, 14, 27], ⟨569, true, (334919/1000000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (334919/1000000)⟩, ⟨156, true, (338639/1000000)⟩, ⟨146, true, (189807/500000)⟩, ⟨259, true, (437173/1000000)⟩, ⟨125, true, (473451/1000000)⟩, ⟨247, false, (281071/500000)⟩, ⟨146, false, (611001/1000000)⟩, ⟨237, true, (327443/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [104, 53, 103, 12, 67], ⟨29, true, (108719/1000000)⟩⟩, ⟨.polynomial 56, [14, 33, 94, 15, 6], ⟨126, true, (173367/1000000)⟩⟩, ⟨.polynomial 69, [95, 51, 14, 34, 7], ⟨269, true, (31911/200000)⟩⟩, ⟨.polynomial 5, [11, 92, 97, 93, 74], ⟨138, true, (59589/500000)⟩⟩, ⟨.polynomial 7, [107, 55, 100, 17, 78], ⟨129, true, (103627/1000000)⟩⟩, ⟨.polynomial 8, [41, 84, 101, 93, 78], ⟨139, true, (3207/25000)⟩⟩, ⟨.polynomial 70, [39, 84, 55, 86, 30], ⟨479, true, (7513/62500)⟩⟩, ⟨.polynomial 9, [19, 86, 2, 88, 71], ⟨149, true, (25249/250000)⟩⟩]
def state44 : List Endpoint := [⟨149, true, (25249/250000)⟩, ⟨479, true, (7513/62500)⟩, ⟨139, true, (3207/25000)⟩, ⟨129, true, (103627/1000000)⟩, ⟨138, true, (59589/500000)⟩, ⟨269, true, (31911/200000)⟩, ⟨126, true, (173367/1000000)⟩, ⟨29, true, (108719/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [50, 25, 92, 24, 21, 105, 73], ⟨47, true, (36911/200000)⟩⟩, ⟨.polynomial 12, [99, 104, 11, 108, 96, 19, 81], ⟨346, true, (35521/250000)⟩⟩, ⟨.polynomial 58, [98, 105, 11, 109, 97, 53, 82], ⟨356, true, (6471/40000)⟩⟩, ⟨.polynomial 72, [89, 48, 96, 24, 5, 44, 77], ⟨137, true, (148017/1000000)⟩⟩, ⟨.polynomial 59, [99, 52, 37, 16, 8, 104, 82], ⟨168, true, (11867/100000)⟩⟩, ⟨.polynomial 17, [61, 9, 108, 101, 56, 100, 88], ⟨568, true, (84491/500000)⟩⟩, ⟨.polynomial 18, [56, 101, 106, 104, 107, 102, 83], ⟨456, true, (9579/50000)⟩⟩, ⟨.polynomial 20, [116, 95, 112, 105, 26, 99, 89], ⟨357, true, (173863/1000000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (173863/1000000)⟩, ⟨456, true, (9579/50000)⟩, ⟨568, true, (84491/500000)⟩, ⟨168, true, (11867/100000)⟩, ⟨137, true, (148017/1000000)⟩, ⟨356, true, (6471/40000)⟩, ⟨346, true, (35521/250000)⟩, ⟨47, true, (36911/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨357, true, (173863/1000000)⟩, ⟨456, true, (9579/50000)⟩, ⟨568, true, (84491/500000)⟩, ⟨168, true, (11867/100000)⟩, ⟨137, true, (148017/1000000)⟩, ⟨356, true, (6471/40000)⟩, ⟨346, true, (35521/250000)⟩, ⟨47, true, (36911/200000)⟩, ⟨149, true, (25249/250000)⟩, ⟨479, true, (7513/62500)⟩, ⟨139, true, (3207/25000)⟩, ⟨129, true, (103627/1000000)⟩, ⟨138, true, (59589/500000)⟩, ⟨269, true, (31911/200000)⟩, ⟨126, true, (173367/1000000)⟩, ⟨29, true, (108719/1000000)⟩, ⟨569, true, (334919/1000000)⟩, ⟨146, true, (189807/500000)⟩, ⟨259, true, (437173/1000000)⟩, ⟨247, false, (281071/500000)⟩, ⟨146, false, (611001/1000000)⟩, ⟨237, true, (327443/1000000)⟩, ⟨15, true, (23731/62500)⟩, ⟨48, true, (160411/500000)⟩, ⟨37, true, (314557/1000000)⟩, ⟨249, true, (357053/500000)⟩, ⟨124, true, (738131/1000000)⟩, ⟨127, true, (221353/1000000)⟩, ⟨579, true, (4053/31250)⟩, ⟨27, true, (32919/250000)⟩, ⟨17, true, (35461/200000)⟩, ⟨16, true, (179943/1000000)⟩, ⟨679, true, (103113/1000000)⟩, ⟨236, true, (1303/10000)⟩, ⟨467, true, (39869/250000)⟩, ⟨267, true, (104143/1000000)⟩, ⟨13, true, (37833/100000)⟩, ⟨245, true, (47197/125000)⟩, ⟨49, true, (56961/125000)⟩, ⟨157, true, (109391/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 42, 44, 46, 47, 48, 52, 58, 61, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [35, 8, 32, 26, 13, 60, 20], ⟨279, true, (166067/1000000)⟩⟩, ⟨.polynomial 22, [85, 17, 39, 73, 16, 2, 47], ⟨56, true, (178723/1000000)⟩⟩, ⟨.polynomial 23, [86, 41, 28, 79, 85, 65, 56], ⟨257, true, (143183/1000000)⟩⟩, ⟨.polynomial 61, [40, 61, 64, 30, 21, 63, 49], ⟨157, true, (21987/200000)⟩⟩, ⟨.polynomial 26, [85, 62, 26, 69, 40, 32, 46], ⟨79, true, (30713/200000)⟩⟩, ⟨.polynomial 28, [12, 35, 65], ⟨14, true, (22743/50000)⟩⟩, ⟨.polynomial 71, [13, 1, 15], ⟨49, true, (57291/125000)⟩⟩, ⟨.polynomial 62, [84, 37, 3], ⟨15, true, (4753/12500)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (4753/12500)⟩, ⟨49, true, (57291/125000)⟩, ⟨14, true, (22743/50000)⟩, ⟨79, true, (30713/200000)⟩, ⟨157, true, (21987/200000)⟩, ⟨257, true, (143183/1000000)⟩, ⟨56, true, (178723/1000000)⟩, ⟨279, true, (166067/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 63, [6, 83, 10], ⟨58, true, (88141/200000)⟩⟩, ⟨.polynomial 31, [42, 23, 76], ⟨123, true, (396667/1000000)⟩⟩, ⟨.polynomial 32, [83, 82, 11], ⟨245, true, (18879/50000)⟩⟩, ⟨.polynomial 66, [58, 84, 25], ⟨146, false, (38133/62500)⟩⟩, ⟨.polynomial 34, [84, 83, 14], ⟨258, true, (177491/500000)⟩⟩, ⟨.polynomial 35, [10, 12, 41], ⟨259, true, (219473/500000)⟩⟩, ⟨.polynomial 37, [48, 23, 46], ⟨469, true, (382797/1000000)⟩⟩, ⟨.polynomial 67, [36, 34], ⟨234, true, (147511/1000000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (147511/1000000)⟩, ⟨469, true, (382797/1000000)⟩, ⟨259, true, (219473/500000)⟩, ⟨258, true, (177491/500000)⟩, ⟨146, false, (38133/62500)⟩, ⟨245, true, (18879/50000)⟩, ⟨123, true, (396667/1000000)⟩, ⟨58, true, (88141/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [8], ⟨13, true, (4753/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [74, 23, 95, 97, 94, 17, 80], ⟨567, true, (51057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 23, 16, 98, 41, 87, 80], ⟨468, true, (135049/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 15, 49, 96, 103, 8, 45], ⟨247, true, (18509/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 16, 50, 97, 102, 92, 34], ⟨267, true, (26081/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 17, 51, 98, 99, 22, 38], ⟨467, true, (15987/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 25, 97, 53, 107, 12, 96], ⟨236, true, (26101/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 28, 95, 0, 52, 47, 100], ⟨67, true, (128673/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (128673/1000000)⟩, ⟨236, true, (26101/200000)⟩, ⟨467, true, (15987/100000)⟩, ⟨267, true, (26081/250000)⟩, ⟨247, true, (18509/50000)⟩, ⟨468, true, (135049/1000000)⟩, ⟨567, true, (51057/500000)⟩, ⟨13, true, (4753/12500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 91, 38, 1, 23, 89, 82], ⟨679, true, (20659/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [65, 91, 4, 2, 36, 35, 83], ⟨169, true, (100913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 27, 98, 99, 109, 20, 18], ⟨16, true, (180487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 44, 41, 100, 101, 96, 39], ⟨368, true, (95777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [75, 88, 55, 8, 75], ⟨127, false, (82663/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [76, 89, 56, 9, 13, 99], ⟨347, true, (102847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 90, 57, 10, 16, 91, 89], ⟨579, true, (64853/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [50, 9, 10, 104, 57, 58], ⟨126, true, (43401/250000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (43401/250000)⟩, ⟨579, true, (64853/500000)⟩, ⟨347, true, (102847/500000)⟩, ⟨127, false, (82663/200000)⟩, ⟨368, true, (95777/1000000)⟩, ⟨16, true, (180487/1000000)⟩, ⟨169, true, (100913/1000000)⟩, ⟨679, true, (20659/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨126, true, (43401/250000)⟩, ⟨579, true, (64853/500000)⟩, ⟨347, true, (102847/500000)⟩, ⟨127, false, (82663/200000)⟩, ⟨368, true, (95777/1000000)⟩, ⟨16, true, (180487/1000000)⟩, ⟨169, true, (100913/1000000)⟩, ⟨679, true, (20659/200000)⟩, ⟨67, true, (128673/1000000)⟩, ⟨236, true, (26101/200000)⟩, ⟨467, true, (15987/100000)⟩, ⟨267, true, (26081/250000)⟩, ⟨247, true, (18509/50000)⟩, ⟨468, true, (135049/1000000)⟩, ⟨567, true, (51057/500000)⟩, ⟨13, true, (4753/12500)⟩, ⟨234, true, (147511/1000000)⟩, ⟨469, true, (382797/1000000)⟩, ⟨258, true, (177491/500000)⟩, ⟨146, false, (38133/62500)⟩, ⟨245, true, (18879/50000)⟩, ⟨58, true, (88141/200000)⟩, ⟨15, true, (4753/12500)⟩, ⟨49, true, (57291/125000)⟩, ⟨157, true, (21987/200000)⟩, ⟨257, true, (143183/1000000)⟩, ⟨56, true, (178723/1000000)⟩, ⟨279, true, (166067/1000000)⟩, ⟨357, true, (173863/1000000)⟩, ⟨137, true, (148017/1000000)⟩, ⟨149, true, (25249/250000)⟩, ⟨479, true, (7513/62500)⟩, ⟨129, true, (103627/1000000)⟩, ⟨569, true, (334919/1000000)⟩, ⟨146, true, (189807/500000)⟩, ⟨247, false, (281071/500000)⟩, ⟨249, true, (357053/500000)⟩, ⟨124, true, (738131/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 32, 36, 40, 41, 43, 48, 49, 51, 57, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [35, 10, 11, 71, 36, 27], ⟨269, true, (159999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [45, 18, 0, 72, 45], ⟨469, false, (77937/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 33, 65, 4, 67, 36, 8], ⟨167, true, (5093/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 4, 66, 31, 18, 25, 77], ⟨17, true, (88977/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 1, 14, 62, 86, 85, 84], ⟨27, true, (26363/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 2, 15, 63, 64, 62, 38], ⟨579, true, (64937/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 37, 16, 43, 6, 38], ⟨127, true, (222237/1000000)⟩⟩, ⟨.polynomial 40, [18, 4], ⟨124, true, (738499/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (738499/1000000)⟩, ⟨127, true, (222237/1000000)⟩, ⟨579, true, (64937/500000)⟩, ⟨27, true, (26363/200000)⟩, ⟨17, true, (88977/500000)⟩, ⟨167, true, (5093/40000)⟩, ⟨469, false, (77937/125000)⟩, ⟨269, true, (159999/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [19, 15], ⟨249, true, (714469/1000000)⟩⟩, ⟨.polynomial 43, [87, 17, 73], ⟨37, true, (314673/1000000)⟩⟩, ⟨.polynomial 44, [86, 83, 23], ⟨48, true, (321049/1000000)⟩⟩, ⟨.polynomial 46, [86, 7, 35], ⟨15, true, (380889/1000000)⟩⟩, ⟨.polynomial 48, [21, 12, 77], ⟨123, true, (397109/1000000)⟩⟩, ⟨.polynomial 65, [22, 24, 77], ⟨237, true, (327829/1000000)⟩⟩, ⟨.polynomial 68, [59, 85, 14], ⟨146, false, (609891/1000000)⟩⟩, ⟨.polynomial 49, [60, 8, 73], ⟨247, false, (280629/500000)⟩⟩]
def state51 : List Endpoint := [⟨247, false, (280629/500000)⟩, ⟨146, false, (609891/1000000)⟩, ⟨237, true, (327829/1000000)⟩, ⟨123, true, (397109/1000000)⟩, ⟨15, true, (380889/1000000)⟩, ⟨48, true, (321049/1000000)⟩, ⟨37, true, (314673/1000000)⟩, ⟨249, true, (714469/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 50, [41, 9, 40], ⟨125, true, (95071/200000)⟩⟩, ⟨.polynomial 52, [42, 44, 11], ⟨259, true, (109781/250000)⟩⟩, ⟨.polynomial 53, [76, 28, 15], ⟨146, true, (76039/200000)⟩⟩, ⟨.polynomial 54, [43, 33, 16], ⟨156, true, (169687/500000)⟩⟩, ⟨.polynomial 55, [34, 14, 27], ⟨569, true, (335283/1000000)⟩⟩, ⟨.polynomial 1, [103, 53, 102, 12, 66], ⟨29, true, (54397/500000)⟩⟩, ⟨.polynomial 56, [14, 33, 93, 15, 6], ⟨126, true, (174093/1000000)⟩⟩, ⟨.polynomial 69, [94, 50, 14, 34, 7], ⟨269, true, (160319/1000000)⟩⟩]
def state52 : List Endpoint := [⟨269, true, (160319/1000000)⟩, ⟨126, true, (174093/1000000)⟩, ⟨29, true, (54397/500000)⟩, ⟨569, true, (335283/1000000)⟩, ⟨156, true, (169687/500000)⟩, ⟨146, true, (76039/200000)⟩, ⟨259, true, (109781/250000)⟩, ⟨125, true, (95071/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 5, [11, 91, 96, 92, 73], ⟨138, true, (119363/1000000)⟩⟩, ⟨.polynomial 7, [106, 55, 99, 17, 77], ⟨129, true, (25921/250000)⟩⟩, ⟨.polynomial 8, [41, 83, 100, 92, 77], ⟨139, true, (128549/1000000)⟩⟩, ⟨.polynomial 73, [13, 85, 39, 56, 30], ⟨347, true, (103167/500000)⟩⟩, ⟨.polynomial 70, [40, 84, 55, 86, 31], ⟨479, true, (6033/50000)⟩⟩, ⟨.polynomial 9, [20, 86, 3, 88, 71], ⟨149, true, (12631/125000)⟩⟩, ⟨.polynomial 57, [50, 26, 92, 25, 22, 105, 73], ⟨47, true, (46229/250000)⟩⟩, ⟨.polynomial 12, [99, 104, 12, 108, 96, 20, 81], ⟨346, true, (17773/125000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (17773/125000)⟩, ⟨47, true, (46229/250000)⟩, ⟨149, true, (12631/125000)⟩, ⟨479, true, (6033/50000)⟩, ⟨347, true, (103167/500000)⟩, ⟨139, true, (128549/1000000)⟩, ⟨129, true, (25921/250000)⟩, ⟨138, true, (119363/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [98, 105, 12, 109, 97, 53, 82], ⟨356, true, (20257/125000)⟩⟩, ⟨.polynomial 72, [89, 49, 96, 25, 6, 45, 77], ⟨137, true, (148301/1000000)⟩⟩, ⟨.polynomial 59, [99, 52, 38, 17, 9, 104, 82], ⟨168, true, (14881/125000)⟩⟩, ⟨.polynomial 17, [61, 10, 108, 101, 56, 100, 88], ⟨568, true, (169393/1000000)⟩⟩, ⟨.polynomial 18, [56, 101, 106, 104, 107, 102, 83], ⟨456, true, (191581/1000000)⟩⟩, ⟨.polynomial 20, [116, 95, 112, 105, 27, 99, 89], ⟨357, true, (86941/500000)⟩⟩, ⟨.polynomial 60, [49, 8, 45, 30, 14, 96, 23], ⟨279, true, (166807/1000000)⟩⟩, ⟨.polynomial 22, [121, 18, 62, 109, 17, 2, 83], ⟨56, true, (35827/200000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (35827/200000)⟩, ⟨279, true, (166807/1000000)⟩, ⟨357, true, (86941/500000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨568, true, (169393/1000000)⟩, ⟨168, true, (14881/125000)⟩, ⟨137, true, (148301/1000000)⟩, ⟨356, true, (20257/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨56, true, (35827/200000)⟩, ⟨279, true, (166807/1000000)⟩, ⟨357, true, (86941/500000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨568, true, (169393/1000000)⟩, ⟨168, true, (14881/125000)⟩, ⟨137, true, (148301/1000000)⟩, ⟨356, true, (20257/125000)⟩, ⟨346, true, (17773/125000)⟩, ⟨47, true, (46229/250000)⟩, ⟨149, true, (12631/125000)⟩, ⟨479, true, (6033/50000)⟩, ⟨347, true, (103167/500000)⟩, ⟨139, true, (128549/1000000)⟩, ⟨129, true, (25921/250000)⟩, ⟨138, true, (119363/1000000)⟩, ⟨126, true, (174093/1000000)⟩, ⟨569, true, (335283/1000000)⟩, ⟨146, true, (76039/200000)⟩, ⟨259, true, (109781/250000)⟩, ⟨247, false, (280629/500000)⟩, ⟨237, true, (327829/1000000)⟩, ⟨15, true, (380889/1000000)⟩, ⟨48, true, (321049/1000000)⟩, ⟨37, true, (314673/1000000)⟩, ⟨249, true, (714469/1000000)⟩, ⟨124, true, (738499/1000000)⟩, ⟨127, true, (222237/1000000)⟩, ⟨579, true, (64937/500000)⟩, ⟨27, true, (26363/200000)⟩, ⟨17, true, (88977/500000)⟩, ⟨16, true, (180487/1000000)⟩, ⟨679, true, (20659/200000)⟩, ⟨236, true, (26101/200000)⟩, ⟨467, true, (15987/100000)⟩, ⟨13, true, (4753/12500)⟩, ⟨245, true, (18879/50000)⟩, ⟨157, true, (21987/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 45, 47, 49, 50, 55, 60, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 23, [82, 37, 26, 75, 81, 61, 52], ⟨257, true, (14343/100000)⟩⟩, ⟨.polynomial 61, [37, 57, 60, 28, 20, 59, 45], ⟨157, true, (27559/250000)⟩⟩, ⟨.polynomial 26, [81, 58, 24, 65, 37, 30, 42], ⟨79, true, (38513/250000)⟩⟩, ⟨.polynomial 28, [12, 33, 61], ⟨14, true, (45587/100000)⟩⟩, ⟨.polynomial 71, [13, 1, 15], ⟨49, true, (114907/250000)⟩⟩, ⟨.polynomial 62, [80, 35, 3], ⟨15, true, (38119/100000)⟩⟩, ⟨.polynomial 63, [6, 79, 10], ⟨58, true, (55191/125000)⟩⟩, ⟨.polynomial 31, [40, 23, 72], ⟨123, true, (198799/500000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (198799/500000)⟩, ⟨58, true, (55191/125000)⟩, ⟨15, true, (38119/100000)⟩, ⟨49, true, (114907/250000)⟩, ⟨14, true, (45587/100000)⟩, ⟨79, true, (38513/250000)⟩, ⟨157, true, (27559/250000)⟩, ⟨257, true, (14343/100000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 32, [79, 78, 11], ⟨245, true, (377581/1000000)⟩⟩, ⟨.polynomial 66, [54, 80, 25], ⟨146, false, (304701/500000)⟩⟩, ⟨.polynomial 34, [80, 79, 14], ⟨258, true, (355393/1000000)⟩⟩, ⟨.polynomial 37, [45, 22, 43], ⟨469, true, (15353/40000)⟩⟩, ⟨.polynomial 67, [33, 32], ⟨234, true, (147969/1000000)⟩⟩, ⟨.polynomial 64, [7], ⟨13, true, (38119/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 22, 90, 92, 89, 16, 75], ⟨567, true, (25529/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 22, 15, 93, 38, 82, 75], ⟨468, true, (33791/250000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (33791/250000)⟩, ⟨567, true, (25529/250000)⟩, ⟨13, true, (38119/100000)⟩, ⟨234, true, (147969/1000000)⟩, ⟨469, true, (15353/40000)⟩, ⟨258, true, (355393/1000000)⟩, ⟨146, false, (304701/500000)⟩, ⟨245, true, (377581/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 14, 46, 91, 98, 7, 42], ⟨247, true, (370329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 15, 47, 92, 97, 87, 33], ⟨267, true, (52213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 16, 48, 93, 94, 21, 36], ⟨467, true, (160049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 24, 92, 50, 102, 11, 91], ⟨236, true, (6531/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [68, 27, 90, 0, 49, 44, 95], ⟨67, true, (32183/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 86, 37, 1, 22, 84, 77], ⟨679, true, (517/5000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [60, 86, 4, 2, 36, 35, 78], ⟨169, true, (6311/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 26, 93, 94, 104, 19, 17], ⟨16, true, (180751/1000000)⟩⟩]
def state57 : List Endpoint := [⟨16, true, (180751/1000000)⟩, ⟨169, true, (6311/62500)⟩, ⟨679, true, (517/5000)⟩, ⟨67, true, (32183/250000)⟩, ⟨236, true, (6531/50000)⟩, ⟨467, true, (160049/1000000)⟩, ⟨267, true, (52213/500000)⟩, ⟨247, true, (370329/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 42, 40, 95, 96, 91, 39], ⟨368, true, (95797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 83, 52, 8, 70], ⟨127, false, (206583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [46, 7, 8, 97, 52, 53], ⟨126, true, (174227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [47, 8, 9, 98, 52, 28], ⟨269, true, (160571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [72, 16, 0, 99, 72], ⟨469, false, (155731/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 40, 92, 41, 94, 47, 6], ⟨167, true, (31853/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [69, 58, 93, 32, 16, 24, 104], ⟨17, true, (1783/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [21, 1, 12, 89, 113, 112, 111], ⟨27, true, (8243/62500)⟩⟩]
def state58 : List Endpoint := [⟨27, true, (8243/62500)⟩, ⟨17, true, (1783/10000)⟩, ⟨167, true, (31853/250000)⟩, ⟨469, false, (155731/250000)⟩, ⟨269, true, (160571/1000000)⟩, ⟨126, true, (174227/1000000)⟩, ⟨127, false, (206583/500000)⟩, ⟨368, true, (95797/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨27, true, (8243/62500)⟩, ⟨17, true, (1783/10000)⟩, ⟨167, true, (31853/250000)⟩, ⟨469, false, (155731/250000)⟩, ⟨126, true, (174227/1000000)⟩, ⟨127, false, (206583/500000)⟩, ⟨368, true, (95797/1000000)⟩, ⟨16, true, (180751/1000000)⟩, ⟨679, true, (517/5000)⟩, ⟨67, true, (32183/250000)⟩, ⟨236, true, (6531/50000)⟩, ⟨467, true, (160049/1000000)⟩, ⟨267, true, (52213/500000)⟩, ⟨247, true, (370329/1000000)⟩, ⟨468, true, (33791/250000)⟩, ⟨567, true, (25529/250000)⟩, ⟨13, true, (38119/100000)⟩, ⟨234, true, (147969/1000000)⟩, ⟨258, true, (355393/1000000)⟩, ⟨146, false, (304701/500000)⟩, ⟨245, true, (377581/1000000)⟩, ⟨58, true, (55191/125000)⟩, ⟨49, true, (114907/250000)⟩, ⟨157, true, (27559/250000)⟩, ⟨257, true, (14343/100000)⟩, ⟨56, true, (35827/200000)⟩, ⟨279, true, (166807/1000000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨137, true, (148301/1000000)⟩, ⟨149, true, (12631/125000)⟩, ⟨479, true, (6033/50000)⟩, ⟨129, true, (25921/250000)⟩, ⟨569, true, (335283/1000000)⟩, ⟨124, true, (738499/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 30, 31, 32, 33, 35, 38, 42, 43, 46, 49, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 2, 11, 54, 55, 53, 32], ⟨579, true, (64987/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 9, 31, 12, 34, 5, 32], ⟨127, true, (222721/1000000)⟩⟩, ⟨.polynomial 40, [14, 4], ⟨124, true, (11542/15625)⟩⟩, ⟨.polynomial 41, [15, 11], ⟨249, true, (178669/250000)⟩⟩, ⟨.polynomial 43, [78, 13, 64], ⟨37, true, (78683/250000)⟩⟩, ⟨.polynomial 44, [77, 74, 19], ⟨48, true, (80291/250000)⟩⟩, ⟨.polynomial 46, [77, 7, 29], ⟨15, true, (11923/31250)⟩⟩, ⟨.polynomial 48, [17, 11, 68], ⟨123, true, (397847/1000000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (397847/1000000)⟩, ⟨15, true, (11923/31250)⟩, ⟨48, true, (80291/250000)⟩, ⟨37, true, (78683/250000)⟩, ⟨249, true, (178669/250000)⟩, ⟨124, true, (11542/15625)⟩, ⟨127, true, (222721/1000000)⟩, ⟨579, true, (64987/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [18, 20, 68], ⟨237, true, (164023/500000)⟩⟩, ⟨.polynomial 68, [50, 76, 13], ⟨146, false, (152317/250000)⟩⟩, ⟨.polynomial 49, [51, 8, 64], ⟨247, false, (280387/500000)⟩⟩, ⟨.polynomial 50, [35, 9, 34], ⟨125, true, (476387/1000000)⟩⟩, ⟨.polynomial 52, [36, 38, 11], ⟨259, true, (440211/1000000)⟩⟩, ⟨.polynomial 53, [67, 24, 15], ⟨146, true, (380461/1000000)⟩⟩, ⟨.polynomial 54, [37, 29, 16], ⟨156, true, (84941/250000)⟩⟩, ⟨.polynomial 55, [30, 14, 23], ⟨569, true, (33549/100000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (33549/100000)⟩, ⟨156, true, (84941/250000)⟩, ⟨146, true, (380461/1000000)⟩, ⟨259, true, (440211/1000000)⟩, ⟨125, true, (476387/1000000)⟩, ⟨247, false, (280387/500000)⟩, ⟨146, false, (152317/250000)⟩, ⟨237, true, (164023/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 1, [94, 47, 93, 12, 57], ⟨29, true, (54417/500000)⟩⟩, ⟨.polynomial 56, [14, 29, 84, 15, 6], ⟨126, true, (174493/1000000)⟩⟩, ⟨.polynomial 69, [85, 44, 14, 30, 7], ⟨269, true, (40187/250000)⟩⟩, ⟨.polynomial 5, [11, 82, 87, 83, 64], ⟨138, true, (119467/1000000)⟩⟩, ⟨.polynomial 7, [97, 49, 90, 17, 68], ⟨129, true, (51857/500000)⟩⟩, ⟨.polynomial 8, [37, 74, 91, 83, 68], ⟨139, true, (128683/1000000)⟩⟩, ⟨.polynomial 73, [13, 76, 35, 50, 27], ⟨347, true, (41353/200000)⟩⟩, ⟨.polynomial 70, [36, 75, 49, 77, 28], ⟨479, true, (15113/125000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (15113/125000)⟩, ⟨347, true, (41353/200000)⟩, ⟨139, true, (128683/1000000)⟩, ⟨129, true, (51857/500000)⟩, ⟨138, true, (119467/1000000)⟩, ⟨269, true, (40187/250000)⟩, ⟨126, true, (174493/1000000)⟩, ⟨29, true, (54417/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 9, [20, 77, 3, 79, 62], ⟨149, true, (101077/1000000)⟩⟩, ⟨.polynomial 57, [45, 26, 83, 25, 22, 96, 64], ⟨47, true, (185107/1000000)⟩⟩, ⟨.polynomial 12, [90, 95, 12, 99, 87, 20, 72], ⟨346, true, (142231/1000000)⟩⟩, ⟨.polynomial 58, [89, 96, 12, 100, 88, 48, 73], ⟨356, true, (81103/500000)⟩⟩, ⟨.polynomial 72, [80, 45, 87, 25, 6, 41, 68], ⟨137, true, (4639/31250)⟩⟩, ⟨.polynomial 59, [90, 47, 35, 17, 9, 95, 73], ⟨168, true, (14907/125000)⟩⟩, ⟨.polynomial 17, [55, 10, 99, 92, 51, 91, 79], ⟨568, true, (169611/1000000)⟩⟩, ⟨.polynomial 20, [106, 85, 102, 95, 26, 89, 79], ⟨357, true, (43473/250000)⟩⟩]
def state62 : List Endpoint := [⟨357, true, (43473/250000)⟩, ⟨568, true, (169611/1000000)⟩, ⟨168, true, (14907/125000)⟩, ⟨137, true, (4639/31250)⟩, ⟨356, true, (81103/500000)⟩, ⟨346, true, (142231/1000000)⟩, ⟨47, true, (185107/1000000)⟩, ⟨149, true, (101077/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 60, [44, 7, 40, 29, 13, 86, 22], ⟨279, true, (6689/40000)⟩⟩, ⟨.polynomial 22, [111, 17, 55, 99, 16, 60, 73], ⟨56, true, (44837/250000)⟩⟩, ⟨.polynomial 23, [112, 57, 31, 105, 111, 91, 82], ⟨257, true, (28713/200000)⟩⟩, ⟨.polynomial 61, [55, 87, 90, 33, 22, 89, 75], ⟨157, true, (110403/1000000)⟩⟩, ⟨.polynomial 26, [111, 88, 29, 95, 52, 35, 72], ⟨79, true, (30861/200000)⟩⟩, ⟨.polynomial 28, [11, 38, 91], ⟨14, true, (456407/1000000)⟩⟩, ⟨.polynomial 71, [12, 1, 14], ⟨49, true, (115079/250000)⟩⟩, ⟨.polynomial 62, [110, 40, 3], ⟨15, true, (381703/1000000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (381703/1000000)⟩, ⟨49, true, (115079/250000)⟩, ⟨14, true, (456407/1000000)⟩, ⟨79, true, (30861/200000)⟩, ⟨157, true, (110403/1000000)⟩, ⟨257, true, (28713/200000)⟩, ⟨56, true, (44837/250000)⟩, ⟨279, true, (6689/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨15, true, (381703/1000000)⟩, ⟨49, true, (115079/250000)⟩, ⟨14, true, (456407/1000000)⟩, ⟨157, true, (110403/1000000)⟩, ⟨257, true, (28713/200000)⟩, ⟨56, true, (44837/250000)⟩, ⟨279, true, (6689/40000)⟩, ⟨357, true, (43473/250000)⟩, ⟨568, true, (169611/1000000)⟩, ⟨168, true, (14907/125000)⟩, ⟨137, true, (4639/31250)⟩, ⟨356, true, (81103/500000)⟩, ⟨346, true, (142231/1000000)⟩, ⟨149, true, (101077/1000000)⟩, ⟨479, true, (15113/125000)⟩, ⟨347, true, (41353/200000)⟩, ⟨139, true, (128683/1000000)⟩, ⟨129, true, (51857/500000)⟩, ⟨138, true, (119467/1000000)⟩, ⟨126, true, (174493/1000000)⟩, ⟨569, true, (33549/100000)⟩, ⟨146, true, (380461/1000000)⟩, ⟨247, false, (280387/500000)⟩, ⟨48, true, (80291/250000)⟩, ⟨37, true, (78683/250000)⟩, ⟨249, true, (178669/250000)⟩, ⟨124, true, (11542/15625)⟩, ⟨127, true, (222721/1000000)⟩, ⟨579, true, (64987/500000)⟩, ⟨27, true, (8243/62500)⟩, ⟨17, true, (1783/10000)⟩, ⟨16, true, (180751/1000000)⟩, ⟨679, true, (517/5000)⟩, ⟨236, true, (6531/50000)⟩, ⟨467, true, (160049/1000000)⟩, ⟨245, true, (377581/1000000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51981353089/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 26, 29, 34, 35, 36, 37, 38, 39, 40, 41, 47, 48, 50, 51, 60, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 63, [5, 72, 8], ⟨58, true, (441959/1000000)⟩⟩, ⟨.polynomial 31, [34, 20, 65], ⟨123, true, (398113/1000000)⟩⟩, ⟨.polynomial 66, [46, 72, 21], ⟨146, false, (304501/500000)⟩⟩, ⟨.polynomial 34, [72, 71, 11], ⟨258, true, (355611/1000000)⟩⟩, ⟨.polynomial 37, [38, 18, 36], ⟨469, true, (384353/1000000)⟩⟩, ⟨.polynomial 64, [5], ⟨13, true, (381703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 18, 81, 83, 80, 13, 66], ⟨567, true, (102117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 18, 12, 84, 30, 73, 66], ⟨468, true, (16903/125000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (16903/125000)⟩, ⟨567, true, (102117/1000000)⟩, ⟨13, true, (381703/1000000)⟩, ⟨469, true, (384353/1000000)⟩, ⟨258, true, (355611/1000000)⟩, ⟨146, false, (304501/500000)⟩, ⟨123, true, (398113/1000000)⟩, ⟨58, true, (441959/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 11, 38, 82, 89, 43, 34], ⟨247, true, (370407/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 12, 39, 83, 88, 78, 28], ⟨267, true, (104483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 13, 40, 84, 85, 46, 31], ⟨467, true, (80069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 20, 83, 42, 93, 9, 82], ⟨236, true, (130683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 23, 81, 0, 41, 36, 86], ⟨67, true, (64381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 77, 32, 1, 19, 75, 68], ⟨679, true, (103459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [51, 77, 4, 2, 31, 30, 69], ⟨169, true, (6313/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 51, 84, 85, 95, 17, 15], ⟨16, true, (180893/1000000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (180893/1000000)⟩, ⟨169, true, (6313/62500)⟩, ⟨679, true, (103459/1000000)⟩, ⟨67, true, (64381/500000)⟩, ⟨236, true, (130683/1000000)⟩, ⟨467, true, (80069/500000)⟩, ⟨267, true, (104483/1000000)⟩, ⟨247, true, (370407/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 37, 35, 86, 87, 82, 34], ⟨368, true, (1497/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 74, 44, 8, 61], ⟨127, false, (12909/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 7, 8, 88, 44, 45], ⟨126, true, (21821/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 8, 9, 89, 44, 25], ⟨269, true, (16089/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [63, 15, 0, 90, 63], ⟨469, false, (124521/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 35, 83, 36, 85, 42, 6], ⟨167, true, (63727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 50, 84, 29, 16, 22, 95], ⟨17, true, (17849/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 1, 12, 80, 104, 103, 102], ⟨27, true, (65963/500000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (65963/500000)⟩, ⟨17, true, (17849/100000)⟩, ⟨167, true, (63727/500000)⟩, ⟨469, false, (124521/200000)⟩, ⟨269, true, (16089/100000)⟩, ⟨126, true, (21821/125000)⟩, ⟨127, false, (12909/31250)⟩, ⟨368, true, (1497/15625)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 2, 13, 81, 82, 80, 44], ⟨579, true, (13003/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 11, 39, 14, 51, 6, 42], ⟨127, true, (222987/1000000)⟩⟩, ⟨.polynomial 40, [16, 4], ⟨124, true, (738787/1000000)⟩⟩, ⟨.polynomial 41, [17, 13], ⟨249, true, (89349/125000)⟩⟩, ⟨.polynomial 43, [105, 15, 91], ⟨37, true, (157381/500000)⟩⟩, ⟨.polynomial 44, [104, 101, 21], ⟨48, true, (40153/125000)⟩⟩, ⟨.polynomial 48, [18, 11, 94], ⟨123, true, (398251/1000000)⟩⟩, ⟨.polynomial 65, [19, 21, 94], ⟨237, true, (164083/500000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (164083/500000)⟩, ⟨123, true, (398251/1000000)⟩, ⟨48, true, (40153/125000)⟩, ⟨37, true, (157381/500000)⟩, ⟨249, true, (89349/125000)⟩, ⟨124, true, (738787/1000000)⟩, ⟨127, true, (222987/1000000)⟩, ⟨579, true, (13003/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨237, true, (164083/500000)⟩, ⟨123, true, (398251/1000000)⟩, ⟨48, true, (40153/125000)⟩, ⟨37, true, (157381/500000)⟩, ⟨249, true, (89349/125000)⟩, ⟨124, true, (738787/1000000)⟩, ⟨127, true, (222987/1000000)⟩, ⟨579, true, (13003/100000)⟩, ⟨27, true, (65963/500000)⟩, ⟨17, true, (17849/100000)⟩, ⟨167, true, (63727/500000)⟩, ⟨126, true, (21821/125000)⟩, ⟨127, false, (12909/31250)⟩, ⟨368, true, (1497/15625)⟩, ⟨16, true, (180893/1000000)⟩, ⟨679, true, (103459/1000000)⟩, ⟨236, true, (130683/1000000)⟩, ⟨467, true, (80069/500000)⟩, ⟨267, true, (104483/1000000)⟩, ⟨247, true, (370407/1000000)⟩, ⟨567, true, (102117/1000000)⟩, ⟨13, true, (381703/1000000)⟩, ⟨258, true, (355611/1000000)⟩, ⟨58, true, (441959/1000000)⟩, ⟨49, true, (115079/250000)⟩, ⟨157, true, (110403/1000000)⟩, ⟨257, true, (28713/200000)⟩, ⟨56, true, (44837/250000)⟩, ⟨279, true, (6689/40000)⟩, ⟨137, true, (4639/31250)⟩, ⟨149, true, (101077/1000000)⟩, ⟨129, true, (51857/500000)⟩, ⟨245, true, (377581/1000000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66770303/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 28, 31, 33, 35, 36, 37, 38, 42, 45, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 68, [41, 66, 11], ⟨146, false, (608927/1000000)⟩⟩, ⟨.polynomial 49, [42, 7, 54], ⟨247, false, (140127/250000)⟩⟩, ⟨.polynomial 50, [28, 8, 27], ⟨125, true, (95391/200000)⟩⟩, ⟨.polynomial 52, [29, 31, 10], ⟨259, true, (22041/50000)⟩⟩, ⟨.polynomial 53, [57, 21, 14], ⟨146, true, (23787/62500)⟩⟩, ⟨.polynomial 54, [30, 25, 15], ⟨156, true, (169987/500000)⟩⟩, ⟨.polynomial 55, [26, 13, 21], ⟨569, true, (167803/500000)⟩⟩, ⟨.polynomial 1, [84, 38, 83, 11, 48], ⟨29, true, (13607/125000)⟩⟩]
def state68 : List Endpoint := [⟨29, true, (13607/125000)⟩, ⟨569, true, (167803/500000)⟩, ⟨156, true, (169987/500000)⟩, ⟨146, true, (23787/62500)⟩, ⟨259, true, (22041/50000)⟩, ⟨125, true, (95391/200000)⟩, ⟨247, false, (140127/250000)⟩, ⟨146, false, (608927/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 56, [13, 26, 74, 14, 6], ⟨126, true, (174713/1000000)⟩⟩, ⟨.polynomial 69, [75, 37, 13, 27, 7], ⟨269, true, (40247/250000)⟩⟩, ⟨.polynomial 5, [11, 72, 77, 73, 55], ⟨138, true, (29881/250000)⟩⟩, ⟨.polynomial 7, [87, 41, 80, 16, 59], ⟨129, true, (103729/1000000)⟩⟩, ⟨.polynomial 8, [33, 64, 81, 73, 59], ⟨139, true, (25751/200000)⟩⟩, ⟨.polynomial 73, [13, 66, 32, 42, 25], ⟨347, true, (206991/1000000)⟩⟩, ⟨.polynomial 70, [33, 65, 42, 67, 26], ⟨479, true, (121039/1000000)⟩⟩, ⟨.polynomial 9, [19, 67, 3, 69, 53], ⟨149, true, (101093/1000000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (101093/1000000)⟩, ⟨479, true, (121039/1000000)⟩, ⟨347, true, (206991/1000000)⟩, ⟨139, true, (25751/200000)⟩, ⟨129, true, (103729/1000000)⟩, ⟨138, true, (29881/250000)⟩, ⟨269, true, (40247/250000)⟩, ⟨126, true, (174713/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 57, [48, 25, 73, 24, 21, 86, 55], ⟨47, true, (185211/1000000)⟩⟩, ⟨.polynomial 58, [78, 85, 11, 89, 77, 40, 63], ⟨356, true, (32457/200000)⟩⟩, ⟨.polynomial 59, [78, 40, 31, 15, 7, 83, 62], ⟨168, true, (119369/1000000)⟩⟩, ⟨.polynomial 17, [46, 8, 87, 80, 42, 79, 68], ⟨568, true, (84863/500000)⟩⟩, ⟨.polynomial 20, [94, 73, 90, 83, 23, 77, 68], ⟨357, true, (173897/1000000)⟩⟩, ⟨.polynomial 60, [39, 5, 36, 26, 11, 74, 20], ⟨279, true, (5233/31250)⟩⟩, ⟨.polynomial 22, [99, 15, 46, 87, 14, 55, 62], ⟨56, true, (89731/500000)⟩⟩, ⟨.polynomial 23, [100, 48, 28, 93, 99, 79, 71], ⟨257, true, (143639/1000000)⟩⟩]
def state70 : List Endpoint := [⟨257, true, (143639/1000000)⟩, ⟨56, true, (89731/500000)⟩, ⟨279, true, (5233/31250)⟩, ⟨357, true, (173897/1000000)⟩, ⟨568, true, (84863/500000)⟩, ⟨168, true, (119369/1000000)⟩, ⟨356, true, (32457/200000)⟩, ⟨47, true, (185211/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [56, 75, 78, 30, 20, 77, 64], ⟨157, true, (3453/31250)⟩⟩, ⟨.polynomial 28, [8, 34, 78], ⟨14, true, (456701/1000000)⟩⟩, ⟨.polynomial 62, [96, 35, 1], ⟨15, true, (190993/500000)⟩⟩, ⟨.polynomial 31, [43, 18, 87], ⟨123, true, (99599/250000)⟩⟩, ⟨.polynomial 66, [69, 94, 19], ⟨146, false, (304391/500000)⟩⟩, ⟨.polynomial 34, [94, 93, 9], ⟨258, true, (177863/500000)⟩⟩, ⟨.polynomial 37, [47, 15, 45], ⟨469, true, (96159/250000)⟩⟩, ⟨.polynomial 64, [4], ⟨13, true, (190993/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (190993/500000)⟩, ⟨469, true, (96159/250000)⟩, ⟨258, true, (177863/500000)⟩, ⟨146, false, (304391/500000)⟩, ⟨123, true, (99599/250000)⟩, ⟨15, true, (190993/500000)⟩, ⟨14, true, (456701/1000000)⟩, ⟨157, true, (3453/31250)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨13, true, (190993/500000)⟩, ⟨469, true, (96159/250000)⟩, ⟨258, true, (177863/500000)⟩, ⟨146, false, (304391/500000)⟩, ⟨123, true, (99599/250000)⟩, ⟨15, true, (190993/500000)⟩, ⟨14, true, (456701/1000000)⟩, ⟨157, true, (3453/31250)⟩, ⟨257, true, (143639/1000000)⟩, ⟨56, true, (89731/500000)⟩, ⟨279, true, (5233/31250)⟩, ⟨357, true, (173897/1000000)⟩, ⟨168, true, (119369/1000000)⟩, ⟨356, true, (32457/200000)⟩, ⟨149, true, (101093/1000000)⟩, ⟨479, true, (121039/1000000)⟩, ⟨347, true, (206991/1000000)⟩, ⟨139, true, (25751/200000)⟩, ⟨129, true, (103729/1000000)⟩, ⟨138, true, (29881/250000)⟩, ⟨126, true, (174713/1000000)⟩, ⟨569, true, (167803/500000)⟩, ⟨146, true, (23787/62500)⟩, ⟨247, false, (140127/250000)⟩, ⟨48, true, (40153/125000)⟩, ⟨249, true, (89349/125000)⟩, ⟨124, true, (738787/1000000)⟩, ⟨127, true, (222987/1000000)⟩, ⟨579, true, (13003/100000)⟩, ⟨17, true, (17849/100000)⟩, ⟨16, true, (180893/1000000)⟩, ⟨245, true, (377581/1000000)⟩, ⟨456, true, (191581/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25955370257/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 27, 30, 34, 36, 37, 38, 39, 41, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 13, 9, 68, 24, 59, 53], ⟨468, true, (16907/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 8, 30, 67, 71, 62, 21], ⟨267, true, (52257/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 9, 31, 68, 69, 34, 24], ⟨467, true, (32037/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [48, 15, 67, 33, 76, 7, 66], ⟨236, true, (65359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 62, 24, 0, 14, 60, 53], ⟨679, true, (103491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [38, 62, 3, 1, 23, 22, 54], ⟨169, true, (4041/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 38, 67, 68, 77, 12, 11], ⟨16, true, (18097/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 29, 27, 69, 70, 66, 26], ⟨368, true, (47907/500000)⟩⟩]
def state72 : List Endpoint := [⟨368, true, (47907/500000)⟩, ⟨16, true, (18097/100000)⟩, ⟨169, true, (4041/40000)⟩, ⟨679, true, (103491/1000000)⟩, ⟨236, true, (65359/500000)⟩, ⟨467, true, (32037/200000)⟩, ⟨267, true, (52257/500000)⟩, ⟨468, true, (16907/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [31, 5, 6, 70, 34, 35], ⟨126, true, (87377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [32, 6, 7, 71, 34, 19], ⟨269, true, (80533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 11, 0, 72, 49], ⟨469, false, (622429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 26, 67, 27, 69, 33, 5], ⟨167, true, (31869/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 40, 68, 23, 12, 17, 77], ⟨17, true, (35719/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 1, 10, 64, 85, 84, 83], ⟨27, true, (131947/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 2, 11, 65, 66, 64, 35], ⟨579, true, (130061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 10, 30, 12, 41, 6, 33], ⟨127, true, (223131/1000000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (223131/1000000)⟩, ⟨579, true, (130061/1000000)⟩, ⟨27, true, (131947/1000000)⟩, ⟨17, true, (35719/200000)⟩, ⟨167, true, (31869/250000)⟩, ⟨469, false, (622429/1000000)⟩, ⟨269, true, (80533/500000)⟩, ⟨126, true, (87377/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨127, true, (223131/1000000)⟩, ⟨579, true, (130061/1000000)⟩, ⟨27, true, (131947/1000000)⟩, ⟨17, true, (35719/200000)⟩, ⟨167, true, (31869/250000)⟩, ⟨126, true, (87377/500000)⟩, ⟨368, true, (47907/500000)⟩, ⟨16, true, (18097/100000)⟩, ⟨679, true, (103491/1000000)⟩, ⟨236, true, (65359/500000)⟩, ⟨267, true, (52257/500000)⟩, ⟨468, true, (16907/125000)⟩, ⟨13, true, (190993/500000)⟩, ⟨258, true, (177863/500000)⟩, ⟨157, true, (3453/31250)⟩, ⟨257, true, (143639/1000000)⟩, ⟨279, true, (5233/31250)⟩, ⟨149, true, (101093/1000000)⟩, ⟨245, true, (377581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22588749/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107999750537/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 15, 16, 18, 23, 24, 26, 30, 47, 51, 53, 54, 55, 56, 58, 59, 60, 61, 63, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 40, [10, 4], ⟨124, true, (18471/25000)⟩⟩, ⟨.polynomial 41, [11, 9], ⟨249, true, (142971/200000)⟩⟩, ⟨.polynomial 44, [47, 44, 13], ⟨48, true, (40157/125000)⟩⟩, ⟨.polynomial 46, [47, 6, 17], ⟨15, true, (382091/1000000)⟩⟩, ⟨.polynomial 48, [13, 9, 40], ⟨123, true, (49809/125000)⟩⟩, ⟨.polynomial 68, [28, 45, 10], ⟨146, false, (608741/1000000)⟩⟩, ⟨.polynomial 49, [29, 6, 37], ⟨247, false, (140091/250000)⟩⟩, ⟨.polynomial 50, [22, 7, 21], ⟨125, true, (238633/500000)⟩⟩]
def state74 : List Endpoint := [⟨125, true, (238633/500000)⟩, ⟨247, false, (140091/250000)⟩, ⟨146, false, (608741/1000000)⟩, ⟨123, true, (49809/125000)⟩, ⟨15, true, (382091/1000000)⟩, ⟨48, true, (40157/125000)⟩, ⟨249, true, (142971/200000)⟩, ⟨124, true, (18471/25000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 52, [23, 24, 9], ⟨259, true, (110289/250000)⟩⟩, ⟨.polynomial 56, [8, 19, 49, 9, 2], ⟨126, true, (174833/1000000)⟩⟩, ⟨.polynomial 69, [50, 26, 8, 20, 3], ⟨269, true, (161119/1000000)⟩⟩, ⟨.polynomial 5, [6, 48, 52, 49, 37], ⟨138, true, (23911/200000)⟩⟩, ⟨.polynomial 7, [59, 29, 55, 11, 40], ⟨129, true, (51869/500000)⟩⟩, ⟨.polynomial 9, [11, 43, 0, 45, 33], ⟨149, true, (50551/500000)⟩⟩, ⟨.polynomial 57, [32, 17, 48, 16, 13, 58, 35], ⟨47, true, (185269/1000000)⟩⟩, ⟨.polynomial 59, [51, 28, 21, 7, 3, 54, 40], ⟨168, true, (11943/100000)⟩⟩]
def state75 : List Endpoint := [⟨168, true, (11943/100000)⟩, ⟨47, true, (185269/1000000)⟩, ⟨149, true, (50551/500000)⟩, ⟨129, true, (51869/500000)⟩, ⟨138, true, (23911/200000)⟩, ⟨269, true, (161119/1000000)⟩, ⟨126, true, (174833/1000000)⟩, ⟨259, true, (110289/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 60, [26, 2, 24, 15, 5, 47, 10], ⟨279, true, (167581/1000000)⟩⟩, ⟨.polynomial 23, [65, 31, 16, 61, 64, 50, 45], ⟨257, true, (449/3125)⟩⟩, ⟨.polynomial 61, [36, 47, 50, 18, 9, 49, 40], ⟨157, true, (55273/500000)⟩⟩, ⟨.polynomial 26, [65, 48, 15, 54, 31, 20, 38], ⟨79, true, (154519/1000000)⟩⟩, ⟨.polynomial 28, [5, 23, 51], ⟨14, true, (14277/31250)⟩⟩, ⟨.polynomial 62, [65, 24, 2], ⟨15, true, (382141/1000000)⟩⟩, ⟨.polynomial 30, [66, 2, 23], ⟨59, true, (18879/50000)⟩⟩, ⟨.polynomial 31, [32, 13, 59], ⟨123, true, (398551/1000000)⟩⟩]
def state76 : List Endpoint := [⟨123, true, (398551/1000000)⟩, ⟨59, true, (18879/50000)⟩, ⟨15, true, (382141/1000000)⟩, ⟨14, true, (14277/31250)⟩, ⟨79, true, (154519/1000000)⟩, ⟨157, true, (55273/500000)⟩, ⟨257, true, (449/3125)⟩, ⟨279, true, (167581/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨123, true, (398551/1000000)⟩, ⟨59, true, (18879/50000)⟩, ⟨15, true, (382141/1000000)⟩, ⟨14, true, (14277/31250)⟩, ⟨257, true, (449/3125)⟩, ⟨279, true, (167581/1000000)⟩, ⟨168, true, (11943/100000)⟩, ⟨126, true, (174833/1000000)⟩, ⟨48, true, (40157/125000)⟩, ⟨249, true, (142971/200000)⟩, ⟨124, true, (18471/25000)⟩, ⟨579, true, (130061/1000000)⟩, ⟨16, true, (18097/100000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 6, 7, 8, 14, 21, 22, 23, 25, 31, 48, 51, 53, 54, 59, 60, 61, 63, 65, 66, 68, 73] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 35, [4, 5, 11], ⟨259, true, (220661/500000)⟩⟩, ⟨.polynomial 64, [3], ⟨13, true, (382141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [16, 8, 24, 14, 26, 2, 23], ⟨236, true, (130737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [16, 21, 10, 0, 8, 20, 18], ⟨679, true, (103509/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (103509/1000000)⟩, ⟨236, true, (130737/1000000)⟩, ⟨13, true, (382141/1000000)⟩, ⟨259, true, (220661/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-382141/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-40157/125000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-14277/31250),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-18879/50000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-398551/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-142971/200000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-18471/25000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-220661/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-167581/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-103509/1000000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (382141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((382141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (40157/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((40157/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (14277/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((14277/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (18879/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((18879/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (398551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((398551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (142971/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((142971/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (18471/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((18471/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (220661/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((220661/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (167581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((167581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (103509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((103509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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

def terminalBox : Box := [((31/251),(419631/1000000)), ((31/251),(52723/125000)), ((72277/125000),(220/251)), ((444761/1000000),(220/251)), ((564827/1000000),(220/251)), ((638427/1000000),(220/251)), ((156027/500000),(110777/200000)), ((43301/200000),(14323/31250)), ((76547/250000),(110777/200000)), ((267899/500000),(156699/200000)), ((743753/1000000),1), ((31/251),(555239/1000000)), ((31/251),(217407/500000)), ((19887/25000),1)]

def box0 : Box := [((31/251),(419631/1000000)), ((31/251),(220939/500000)), ((274403/500000),(220/251)), ((444761/1000000),(220/251)), ((55429/100000),(220/251)), ((580369/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((2673/10000),(110777/200000)), ((49691/100000),(156699/200000)), ((718487/1000000),1), ((31/251),(555239/1000000)), ((31/251),(44571/100000)), ((743473/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(220253/500000)⟩, ⟨0,5,true,(279747/500000)⟩, ⟨1,3,true,(444761/1000000)⟩, ⟨1,11,false,(555239/1000000)⟩, ⟨2,0,false,(419631/1000000)⟩, ⟨2,5,true,(580369/1000000)⟩, ⟨3,4,true,(55429/100000)⟩, ⟨3,12,false,(44571/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(419631/1000000)), ((31/251),(52723/125000)), ((72277/125000),(220/251)), ((444761/1000000),(220/251)), ((564827/1000000),(220/251)), ((638427/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((2673/10000),(110777/200000)), ((49691/100000),(156699/200000)), ((743753/1000000),1), ((31/251),(555239/1000000)), ((31/251),(435173/1000000)), ((19887/25000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(52723/125000)⟩, ⟨4,2,true,(72277/125000)⟩, ⟨5,13,true,(784163/1000000)⟩, ⟨6,5,true,(638427/1000000)⟩, ⟨7,4,true,(564827/1000000)⟩, ⟨7,12,false,(435173/1000000)⟩, ⟨8,10,true,(743753/1000000)⟩, ⟨9,13,true,(19887/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨10,8,true,(145543/500000)⟩, ⟨11,8,true,(19101/62500)⟩, ⟨12,9,true,(267613/500000)⟩, ⟨13,6,true,(156027/500000)⟩, ⟨14,12,false,(217407/500000)⟩, ⟨15,7,false,(14323/31250)⟩, ⟨11,8,true,(76547/250000)⟩, ⟨12,9,true,(267899/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1956555947/10000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1005622088151/15687500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-11288317671/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2038674333719/25100000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-291061793/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1955789183227/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-23434337911129/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7282230759/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7257042535587/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-39639911491/1004000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-10901237123/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((9855099001489/123048828125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨469, false, (20898750863/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (70837223/125500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68601174358097/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6724908399/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10524839986453/50200000000000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (101719565589379/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11214918887/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (20898750863/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20898750863/31500500000))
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
    cap_seed hs (3,5,6) true (70837223/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((70837223/125500000))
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
    cap_seed hs (3,4,9) true (6460237663/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((6460237663/7875125000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6460237663/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6460237663/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (170733122641903/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((170733122641903/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (51665148811/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51665148811/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (68601174358097/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-68601174358097/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6724908399/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6724908399/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35546659/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35546659/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (10524839986453/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-10524839986453/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (117638657/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-117638657/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (101719565589379/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-101719565589379/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (572597560541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-572597560541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11214918887/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11214918887/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [55, 51, 36], ⟨245, true, (146371/500000)⟩⟩, ⟨.polynomial 1, [57, 52, 56, 53, 11], ⟨126, true, (37573/250000)⟩⟩, ⟨.polynomial 2, [57, 51, 55, 53, 12], ⟨269, true, (13303/100000)⟩⟩, ⟨.polynomial 3, [77, 44, 75, 46, 23], ⟨356, true, (160509/1000000)⟩⟩, ⟨.polynomial 4, [47, 43, 46, 45, 6], ⟨138, true, (108659/1000000)⟩⟩, ⟨.polynomial 5, [59, 35, 58, 36, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [83, 36, 69, 62, 24], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 7, [80, 34, 70, 50, 24], ⟨139, true, (119137/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (119137/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (108659/1000000)⟩, ⟨356, true, (160509/1000000)⟩, ⟨269, true, (13303/100000)⟩, ⟨126, true, (37573/250000)⟩, ⟨245, true, (146371/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 35, 1, 41, 14], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [33, 83, 47, 76, 1, 75, 25], ⟨137, true, (136787/1000000)⟩⟩, ⟨.polynomial 10, [9, 71, 43, 85, 63, 76, 16], ⟨47, true, (33339/250000)⟩⟩, ⟨.polynomial 11, [57, 73, 43, 81, 52, 79, 26], ⟨346, true, (126803/1000000)⟩⟩, ⟨.polynomial 12, [85, 63, 53, 90, 84, 64, 25], ⟨16, true, (106497/1000000)⟩⟩, ⟨.polynomial 13, [54, 63, 52, 65, 8, 64, 26], ⟨168, true, (97931/1000000)⟩⟩, ⟨.polynomial 14, [92, 55, 65, 87, 90, 57, 26], ⟨56, true, (144221/1000000)⟩⟩, ⟨.polynomial 15, [84, 10, 77, 61, 83, 56, 35], ⟨468, true, (120667/1000000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (120667/1000000)⟩, ⟨56, true, (144221/1000000)⟩, ⟨168, true, (97931/1000000)⟩, ⟨16, true, (106497/1000000)⟩, ⟨346, true, (126803/1000000)⟩, ⟨47, true, (33339/250000)⟩, ⟨137, true, (136787/1000000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 11, 78, 59, 81, 57, 36], ⟨568, true, (142881/1000000)⟩⟩, ⟨.polynomial 17, [16, 58, 68, 63, 72, 60, 29], ⟨456, true, (46779/250000)⟩⟩, ⟨.polynomial 18, [73, 8, 66, 64, 72, 59, 30], ⟨467, true, (124631/1000000)⟩⟩, ⟨.polynomial 19, [93, 50, 85, 65, 90, 56, 37], ⟨357, true, (174367/1000000)⟩⟩, ⟨.polynomial 20, [79, 11, 58, 76, 77, 51, 25], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 21, [100, 50, 77, 87, 98, 56, 39], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 22, [78, 45, 13, 70, 15, 3, 30], ⟨167, true, (48913/500000)⟩⟩, ⟨.polynomial 23, [79, 46, 54, 20, 77, 48, 23], ⟨127, true, (155041/1000000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (155041/1000000)⟩, ⟨167, true, (48913/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨357, true, (174367/1000000)⟩, ⟨467, true, (124631/1000000)⟩, ⟨456, true, (46779/250000)⟩, ⟨568, true, (142881/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 48, 91, 62, 97, 50, 27], ⟨79, true, (119961/1000000)⟩⟩, ⟨.polynomial 25, [97, 12, 66], ⟨13, true, (292497/1000000)⟩⟩, ⟨.polynomial 26, [15, 90, 57], ⟨14, true, (79839/250000)⟩⟩, ⟨.polynomial 27, [96, 89, 11], ⟨48, true, (306667/1000000)⟩⟩, ⟨.polynomial 28, [94, 3, 54], ⟨59, true, (305961/1000000)⟩⟩, ⟨.polynomial 29, [89, 27, 70], ⟨123, true, (84073/250000)⟩⟩, ⟨.polynomial 30, [85, 81, 12], ⟨245, true, (93279/250000)⟩⟩, ⟨.polynomial 31, [82, 78, 14], ⟨258, true, (328881/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (328881/1000000)⟩, ⟨245, true, (93279/250000)⟩, ⟨123, true, (84073/250000)⟩, ⟨59, true, (305961/1000000)⟩, ⟨48, true, (306667/1000000)⟩, ⟨14, true, (79839/250000)⟩, ⟨13, true, (292497/1000000)⟩, ⟨79, true, (119961/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [10, 11, 58], ⟨259, true, (89751/250000)⟩⟩, ⟨.polynomial 33, [13, 71, 59], ⟨359, true, (360367/1000000)⟩⟩, ⟨.polynomial 34, [65, 15, 11], ⟨146, true, (315457/1000000)⟩⟩, ⟨.polynomial 35, [16, 29, 58], ⟨469, true, (32087/100000)⟩⟩, ⟨.polynomial 36, [10, 55], ⟨17, true, (107539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 25, 106, 109, 103, 17, 72], ⟨567, true, (102227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 34, 23, 110, 10, 82, 72], ⟨468, true, (4129/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 70, 2, 28, 10, 72, 66], ⟨579, true, (59651/500000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (59651/500000)⟩, ⟨468, true, (4129/31250)⟩, ⟨567, true, (102227/1000000)⟩, ⟨17, true, (107539/1000000)⟩, ⟨469, true, (32087/100000)⟩, ⟨146, true, (315457/1000000)⟩, ⟨359, true, (360367/1000000)⟩, ⟨259, true, (89751/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (59651/500000)⟩, ⟨468, true, (4129/31250)⟩, ⟨567, true, (102227/1000000)⟩, ⟨17, true, (107539/1000000)⟩, ⟨469, true, (32087/100000)⟩, ⟨146, true, (315457/1000000)⟩, ⟨359, true, (360367/1000000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (328881/1000000)⟩, ⟨245, true, (93279/250000)⟩, ⟨123, true, (84073/250000)⟩, ⟨14, true, (79839/250000)⟩, ⟨13, true, (292497/1000000)⟩, ⟨79, true, (119961/1000000)⟩, ⟨127, true, (155041/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨357, true, (174367/1000000)⟩, ⟨456, true, (46779/250000)⟩, ⟨56, true, (144221/1000000)⟩, ⟨168, true, (97931/1000000)⟩, ⟨16, true, (106497/1000000)⟩, ⟨47, true, (33339/250000)⟩, ⟨137, true, (136787/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (119137/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (108659/1000000)⟩, ⟨356, true, (160509/1000000)⟩, ⟨126, true, (37573/250000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68601174358097/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10524839986453/50200000000000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11214918887/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 22, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 38, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 67, 68, 69, 71, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 91, 93, 95, 96, 98, 102, 103, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 53, 3, 75, 83, 68, 29], ⟨267, true, (101073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [45, 1, 14, 76, 87, 10, 70], ⟨247, true, (44323/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 2, 15, 77, 79, 20, 6], ⟨467, true, (17777/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 23, 76, 24, 90, 13, 75], ⟨236, true, (15381/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 32, 72, 0, 86, 83, 79], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 66, 34, 1, 13, 67, 57], ⟨568, true, (31971/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 67, 35, 2, 22, 65, 56], ⟨679, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [46, 67, 6, 3, 33, 32, 57], ⟨169, true, (98139/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (98139/1000000)⟩, ⟨679, true, (3953/40000)⟩, ⟨568, true, (31971/200000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (15381/125000)⟩, ⟨467, true, (17777/125000)⟩, ⟨247, true, (44323/125000)⟩, ⟨267, true, (101073/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 26, 76, 78, 92, 19, 84], ⟨16, true, (74689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 27, 77, 79, 78, 16], ⟨269, true, (4499/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [48, 28, 78, 80, 47, 68], ⟨146, false, (19373/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [49, 29, 79, 81, 47, 66], ⟨469, false, (624107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 17, 41, 82, 84, 76, 39], ⟨368, true, (94661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [50, 67, 27, 11, 55, 53], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [51, 68, 28, 12, 83, 38], ⟨479, true, (7073/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 69, 38, 80, 21, 70, 66], ⟨579, true, (15171/125000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (15171/125000)⟩, ⟨479, true, (7073/62500)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94661/1000000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨146, false, (19373/31250)⟩, ⟨269, true, (4499/31250)⟩, ⟨16, true, (74689/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 1, 75, 81, 77, 21, 8], ⟨167, true, (29883/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 1, 76, 34, 29, 93, 91], ⟨17, true, (148127/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 15, 72, 104, 102, 101], ⟨27, true, (128863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 12, 4, 16, 90, 48, 45], ⟨127, true, (12583/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [8, 13, 5, 17, 89, 10], ⟨279, true, (135997/1000000)⟩⟩, ⟨.polynomial 37, [20, 4], ⟨124, true, (145491/200000)⟩⟩, ⟨.polynomial 38, [21, 15], ⟨249, true, (176687/250000)⟩⟩, ⟨.polynomial 39, [103, 14, 84], ⟨13, true, (167689/500000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (167689/500000)⟩, ⟨249, true, (176687/250000)⟩, ⟨124, true, (145491/200000)⟩, ⟨279, true, (135997/1000000)⟩, ⟨127, true, (12583/62500)⟩, ⟨27, true, (128863/1000000)⟩, ⟨17, true, (148127/1000000)⟩, ⟨167, true, (29883/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [104, 19, 84], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 41, [102, 98, 26], ⟨48, true, (19883/62500)⟩⟩, ⟨.polynomial 42, [48, 39, 11], ⟨49, true, (73297/200000)⟩⟩, ⟨.polynomial 43, [102, 9, 80], ⟨15, true, (334127/1000000)⟩⟩, ⟨.polynomial 44, [47, 101, 22], ⟨58, true, (99269/250000)⟩⟩, ⟨.polynomial 45, [25, 97, 57], ⟨235, true, (376557/1000000)⟩⟩, ⟨.polynomial 46, [26, 59, 91], ⟨123, true, (18317/50000)⟩⟩, ⟨.polynomial 47, [27, 30, 91], ⟨237, true, (317121/1000000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (317121/1000000)⟩, ⟨123, true, (18317/50000)⟩, ⟨235, true, (376557/1000000)⟩, ⟨58, true, (99269/250000)⟩, ⟨15, true, (334127/1000000)⟩, ⟨49, true, (73297/200000)⟩, ⟨48, true, (19883/62500)⟩, ⟨37, true, (75493/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (317121/1000000)⟩, ⟨123, true, (18317/50000)⟩, ⟨235, true, (376557/1000000)⟩, ⟨58, true, (99269/250000)⟩, ⟨15, true, (334127/1000000)⟩, ⟨49, true, (73297/200000)⟩, ⟨48, true, (19883/62500)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (167689/500000)⟩, ⟨249, true, (176687/250000)⟩, ⟨124, true, (145491/200000)⟩, ⟨279, true, (135997/1000000)⟩, ⟨127, true, (12583/62500)⟩, ⟨27, true, (128863/1000000)⟩, ⟨17, true, (148127/1000000)⟩, ⟨167, true, (29883/250000)⟩, ⟨579, true, (15171/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94661/1000000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨146, false, (19373/31250)⟩, ⟨16, true, (74689/500000)⟩, ⟨679, true, (3953/40000)⟩, ⟨568, true, (31971/200000)⟩, ⟨236, true, (15381/125000)⟩, ⟨467, true, (17777/125000)⟩, ⟨247, true, (44323/125000)⟩, ⟨267, true, (101073/1000000)⟩, ⟨567, true, (102227/1000000)⟩, ⟨245, true, (93279/250000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨356, true, (160509/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68601174358097/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11214918887/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 28, 29, 30, 31, 34, 41, 47, 56, 58, 60, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 104, 105, 106, 107, 109, 110, 112, 113, 115, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [40, 12, 56], ⟨247, false, (582167/1000000)⟩⟩, ⟨.polynomial 49, [31, 13, 56], ⟨125, true, (425987/1000000)⟩⟩, ⟨.polynomial 50, [71, 70, 25], ⟨258, true, (69171/200000)⟩⟩, ⟨.polynomial 51, [33, 14, 19], ⟨259, true, (12157/31250)⟩⟩, ⟨.polynomial 52, [60, 29, 19], ⟨146, true, (88687/250000)⟩⟩, ⟨.polynomial 53, [33, 21, 27], ⟨569, true, (16121/50000)⟩⟩, ⟨.polynomial 54, [88, 38, 86, 15, 46], ⟨29, true, (105929/1000000)⟩⟩, ⟨.polynomial 2, [77, 3, 16, 76, 48], ⟨269, true, (18727/125000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (18727/125000)⟩, ⟨29, true, (105929/1000000)⟩, ⟨569, true, (16121/50000)⟩, ⟨146, true, (88687/250000)⟩, ⟨259, true, (12157/31250)⟩, ⟨258, true, (69171/200000)⟩, ⟨125, true, (425987/1000000)⟩, ⟨247, false, (582167/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [18, 35, 78, 20, 7], ⟨126, true, (79229/500000)⟩⟩, ⟨.polynomial 56, [10, 75, 80, 76, 53], ⟨138, true, (117663/1000000)⟩⟩, ⟨.polynomial 6, [90, 41, 83, 20, 58], ⟨129, true, (20383/200000)⟩⟩, ⟨.polynomial 7, [19, 64, 84, 76, 58], ⟨139, true, (63541/500000)⟩⟩, ⟨.polynomial 8, [21, 65, 1, 69, 49], ⟨149, true, (24969/250000)⟩⟩, ⟨.polynomial 9, [65, 91, 74, 17, 1, 87, 59], ⟨137, true, (5827/40000)⟩⟩, ⟨.polynomial 57, [43, 28, 74, 27, 24, 88, 52], ⟨47, true, (42311/250000)⟩⟩, ⟨.polynomial 11, [82, 87, 10, 91, 78, 21, 60], ⟨346, true, (140991/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (140991/1000000)⟩, ⟨47, true, (42311/250000)⟩, ⟨137, true, (5827/40000)⟩, ⟨149, true, (24969/250000)⟩, ⟨139, true, (63541/500000)⟩, ⟨129, true, (20383/200000)⟩, ⟨138, true, (117663/1000000)⟩, ⟨126, true, (79229/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [79, 13, 34, 14, 6, 85, 59], ⟨168, true, (277/2500)⟩⟩, ⟨.polynomial 14, [98, 80, 86, 25, 96, 82, 59], ⟨56, true, (30433/200000)⟩⟩, ⟨.polynomial 16, [0, 8, 90, 83, 21, 81, 67], ⟨568, true, (20363/125000)⟩⟩, ⟨.polynomial 17, [48, 82, 88, 86, 89, 84, 61], ⟨456, true, (99221/500000)⟩⟩, ⟨.polynomial 18, [90, 6, 47, 87, 46, 83, 62], ⟨467, true, (142267/1000000)⟩⟩, ⟨.polynomial 19, [99, 77, 95, 88, 28, 81, 69], ⟨357, true, (35627/200000)⟩⟩, ⟨.polynomial 58, [49, 9, 44, 32, 14, 78, 42], ⟨279, true, (154723/1000000)⟩⟩, ⟨.polynomial 59, [105, 17, 28, 92, 16, 3, 62], ⟨56, true, (165499/1000000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (165499/1000000)⟩, ⟨279, true, (154723/1000000)⟩, ⟨357, true, (35627/200000)⟩, ⟨467, true, (142267/1000000)⟩, ⟨456, true, (99221/500000)⟩, ⟨568, true, (20363/125000)⟩, ⟨56, true, (30433/200000)⟩, ⟨168, true, (277/2500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [106, 79, 34, 98, 104, 83, 72], ⟨257, true, (135791/1000000)⟩⟩, ⟨.polynomial 60, [54, 77, 82, 37, 21, 81, 64], ⟨157, true, (25557/250000)⟩⟩, ⟨.polynomial 24, [104, 78, 30, 87, 34, 42, 61], ⟨79, true, (142647/1000000)⟩⟩, ⟨.polynomial 26, [12, 41, 83], ⟨14, true, (410371/1000000)⟩⟩, ⟨.polynomial 61, [102, 42, 2], ⟨15, true, (68671/200000)⟩⟩, ⟨.polynomial 62, [5, 101, 10], ⟨58, true, (421403/1000000)⟩⟩, ⟨.polynomial 29, [54, 21, 93], ⟨123, true, (187253/500000)⟩⟩, ⟨.polynomial 30, [101, 100, 11], ⟨245, true, (192221/500000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (192221/500000)⟩, ⟨123, true, (187253/500000)⟩, ⟨58, true, (421403/1000000)⟩, ⟨15, true, (68671/200000)⟩, ⟨14, true, (410371/1000000)⟩, ⟨79, true, (142647/1000000)⟩, ⟨157, true, (25557/250000)⟩, ⟨257, true, (135791/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [7, 44, 6], ⟨125, true, (439347/1000000)⟩⟩, ⟨.polynomial 32, [8, 10, 49], ⟨259, true, (205941/500000)⟩⟩, ⟨.polynomial 34, [90, 13, 49], ⟨146, true, (354799/1000000)⟩⟩, ⟨.polynomial 64, [35, 34], ⟨234, true, (68327/500000)⟩⟩, ⟨.polynomial 65, [7], ⟨13, true, (68671/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [88, 21, 112, 114, 111, 15, 96], ⟨567, true, (51327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [88, 71, 14, 115, 44, 104, 96], ⟨468, true, (67113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [88, 102, 60, 116, 9, 103, 93], ⟨568, true, (164683/1000000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (164683/1000000)⟩, ⟨468, true, (67113/500000)⟩, ⟨567, true, (51327/500000)⟩, ⟨13, true, (68671/200000)⟩, ⟨234, true, (68327/500000)⟩, ⟨146, true, (354799/1000000)⟩, ⟨259, true, (205941/500000)⟩, ⟨125, true, (439347/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨568, true, (164683/1000000)⟩, ⟨468, true, (67113/500000)⟩, ⟨567, true, (51327/500000)⟩, ⟨13, true, (68671/200000)⟩, ⟨234, true, (68327/500000)⟩, ⟨146, true, (354799/1000000)⟩, ⟨259, true, (205941/500000)⟩, ⟨125, true, (439347/1000000)⟩, ⟨245, true, (192221/500000)⟩, ⟨123, true, (187253/500000)⟩, ⟨15, true, (68671/200000)⟩, ⟨14, true, (410371/1000000)⟩, ⟨79, true, (142647/1000000)⟩, ⟨157, true, (25557/250000)⟩, ⟨257, true, (135791/1000000)⟩, ⟨56, true, (165499/1000000)⟩, ⟨279, true, (154723/1000000)⟩, ⟨357, true, (35627/200000)⟩, ⟨456, true, (99221/500000)⟩, ⟨168, true, (277/2500)⟩, ⟨47, true, (42311/250000)⟩, ⟨149, true, (24969/250000)⟩, ⟨139, true, (63541/500000)⟩, ⟨129, true, (20383/200000)⟩, ⟨138, true, (117663/1000000)⟩, ⟨126, true, (79229/500000)⟩, ⟨569, true, (16121/50000)⟩, ⟨247, false, (582167/1000000)⟩, ⟨235, true, (376557/1000000)⟩, ⟨37, true, (75493/250000)⟩, ⟨249, true, (176687/250000)⟩, ⟨124, true, (145491/200000)⟩, ⟨127, true, (12583/62500)⟩, ⟨27, true, (128863/1000000)⟩, ⟨17, true, (148127/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨146, false, (19373/31250)⟩, ⟨16, true, (74689/500000)⟩, ⟨356, true, (160509/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 25, 27, 28, 29, 30, 31, 34, 39, 42, 47, 49, 50, 52, 53, 54, 57, 59, 60, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 13, 34, 76, 83, 8, 31], ⟨247, true, (365857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 14, 35, 77, 82, 72, 26], ⟨267, true, (102223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 15, 36, 78, 79, 20, 7], ⟨467, true, (30711/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 22, 77, 41, 87, 12, 76], ⟨236, true, (15971/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 43, 75, 0, 37, 33, 80], ⟨67, true, (63227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [53, 71, 30, 1, 33, 72], ⟨356, true, (81363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 72, 31, 2, 22, 70, 63], ⟨679, true, (101697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [42, 72, 5, 3, 30, 29, 64], ⟨169, true, (10031/100000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (10031/100000)⟩, ⟨679, true, (101697/1000000)⟩, ⟨356, true, (81363/500000)⟩, ⟨67, true, (63227/500000)⟩, ⟨236, true, (15971/125000)⟩, ⟨467, true, (30711/200000)⟩, ⟨267, true, (102223/1000000)⟩, ⟨247, true, (365857/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [55, 26, 79, 80, 90, 19, 18], ⟨16, true, (8531/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 27, 80, 81, 40, 16], ⟨126, true, (159527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 15, 0, 82, 83, 78, 34], ⟨368, true, (1494/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 70, 43, 10, 15, 80], ⟨347, true, (210131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 71, 44, 11, 42, 33], ⟨479, true, (58339/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 72, 45, 12, 19, 73, 71], ⟨579, true, (63417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [41, 11, 12, 86, 45, 46], ⟨126, true, (31979/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 2, 79, 3, 81, 20, 7], ⟨167, true, (15569/125000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (15569/125000)⟩, ⟨126, true, (31979/200000)⟩, ⟨579, true, (63417/500000)⟩, ⟨479, true, (58339/500000)⟩, ⟨347, true, (210131/1000000)⟩, ⟨368, true, (1494/15625)⟩, ⟨126, true, (159527/1000000)⟩, ⟨16, true, (8531/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 2, 80, 33, 19, 26, 91], ⟨17, true, (16609/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [54, 1, 14, 76, 100, 99, 98], ⟨27, true, (130369/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 2, 15, 77, 78, 76, 44], ⟨579, true, (15927/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 12, 6, 16, 50, 4, 42], ⟨127, true, (53671/250000)⟩⟩, ⟨.polynomial 37, [18, 4], ⟨124, true, (5869/8000)⟩⟩, ⟨.polynomial 38, [19, 14], ⟨249, true, (71077/100000)⟩⟩, ⟨.polynomial 39, [101, 13, 88], ⟨13, true, (17831/50000)⟩⟩, ⟨.polynomial 40, [102, 18, 88], ⟨37, true, (156227/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (156227/500000)⟩, ⟨13, true, (17831/50000)⟩, ⟨249, true, (71077/100000)⟩, ⟨124, true, (5869/8000)⟩, ⟨127, true, (53671/250000)⟩, ⟨579, true, (15927/125000)⟩, ⟨27, true, (130369/1000000)⟩, ⟨17, true, (16609/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [101, 98, 25], ⟨48, true, (160113/500000)⟩⟩, ⟨.polynomial 42, [45, 37, 12], ⟨49, true, (428569/1000000)⟩⟩, ⟨.polynomial 43, [102, 9, 39], ⟨15, true, (180659/500000)⟩⟩, ⟨.polynomial 44, [42, 101, 27], ⟨58, true, (211591/500000)⟩⟩, ⟨.polynomial 45, [24, 99, 22], ⟨235, true, (191747/500000)⟩⟩, ⟨.polynomial 46, [25, 14, 95], ⟨123, true, (380663/1000000)⟩⟩, ⟨.polynomial 47, [26, 28, 95], ⟨237, true, (322991/1000000)⟩⟩, ⟨.polynomial 48, [77, 11, 90], ⟨247, false, (568811/1000000)⟩⟩]
def state17 : List Endpoint := [⟨247, false, (568811/1000000)⟩, ⟨237, true, (322991/1000000)⟩, ⟨123, true, (380663/1000000)⟩, ⟨235, true, (191747/500000)⟩, ⟨58, true, (211591/500000)⟩, ⟨15, true, (180659/500000)⟩, ⟨49, true, (428569/1000000)⟩, ⟨48, true, (160113/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, false, (568811/1000000)⟩, ⟨237, true, (322991/1000000)⟩, ⟨123, true, (380663/1000000)⟩, ⟨235, true, (191747/500000)⟩, ⟨58, true, (211591/500000)⟩, ⟨15, true, (180659/500000)⟩, ⟨49, true, (428569/1000000)⟩, ⟨48, true, (160113/500000)⟩, ⟨37, true, (156227/500000)⟩, ⟨13, true, (17831/50000)⟩, ⟨249, true, (71077/100000)⟩, ⟨124, true, (5869/8000)⟩, ⟨127, true, (53671/250000)⟩, ⟨579, true, (15927/125000)⟩, ⟨27, true, (130369/1000000)⟩, ⟨17, true, (16609/100000)⟩, ⟨167, true, (15569/125000)⟩, ⟨368, true, (1494/15625)⟩, ⟨16, true, (8531/50000)⟩, ⟨679, true, (101697/1000000)⟩, ⟨236, true, (15971/125000)⟩, ⟨467, true, (30711/200000)⟩, ⟨267, true, (102223/1000000)⟩, ⟨568, true, (164683/1000000)⟩, ⟨567, true, (51327/500000)⟩, ⟨245, true, (192221/500000)⟩, ⟨157, true, (25557/250000)⟩, ⟨257, true, (135791/1000000)⟩, ⟨56, true, (165499/1000000)⟩, ⟨279, true, (154723/1000000)⟩, ⟨149, true, (24969/250000)⟩, ⟨129, true, (20383/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨146, false, (19373/31250)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 25, 28, 29, 30, 32, 34, 40, 45, 46, 47, 48, 53, 55, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [27, 12, 26], ⟨125, true, (452703/1000000)⟩⟩, ⟨.polynomial 50, [67, 66, 24], ⟨258, true, (350683/1000000)⟩⟩, ⟨.polynomial 51, [29, 31, 15], ⟨259, true, (41793/100000)⟩⟩, ⟨.polynomial 52, [57, 24, 19], ⟨146, true, (371107/1000000)⟩⟩, ⟨.polynomial 53, [28, 17, 23], ⟨569, true, (331767/1000000)⟩⟩, ⟨.polynomial 54, [83, 36, 82, 15, 46], ⟨29, true, (6741/62500)⟩⟩, ⟨.polynomial 2, [73, 3, 16, 72, 48], ⟨269, true, (77159/500000)⟩⟩, ⟨.polynomial 55, [18, 29, 74, 19, 7], ⟨126, true, (83471/500000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (83471/500000)⟩, ⟨269, true, (77159/500000)⟩, ⟨29, true, (6741/62500)⟩, ⟨569, true, (331767/1000000)⟩, ⟨146, true, (371107/1000000)⟩, ⟨259, true, (41793/100000)⟩, ⟨258, true, (350683/1000000)⟩, ⟨125, true, (452703/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [10, 71, 76, 72, 53], ⟨138, true, (59841/500000)⟩⟩, ⟨.polynomial 66, [12, 70, 29, 71, 52], ⟨356, true, (20463/125000)⟩⟩, ⟨.polynomial 6, [87, 40, 80, 21, 58], ⟨129, true, (102943/1000000)⟩⟩, ⟨.polynomial 7, [20, 64, 81, 73, 58], ⟨139, true, (5203/40000)⟩⟩, ⟨.polynomial 8, [22, 65, 1, 67, 50], ⟨149, true, (201/2000)⟩⟩, ⟨.polynomial 57, [38, 28, 71, 27, 24, 84, 52], ⟨47, true, (90317/500000)⟩⟩, ⟨.polynomial 11, [78, 83, 10, 87, 75, 21, 60], ⟨346, true, (14327/100000)⟩⟩, ⟨.polynomial 13, [76, 13, 32, 14, 6, 81, 59], ⟨168, true, (57789/500000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (57789/500000)⟩, ⟨346, true, (14327/100000)⟩, ⟨47, true, (90317/500000)⟩, ⟨149, true, (201/2000)⟩, ⟨139, true, (5203/40000)⟩, ⟨129, true, (102943/1000000)⟩, ⟨356, true, (20463/125000)⟩, ⟨138, true, (59841/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [44, 7, 85, 78, 20, 77, 65], ⟨568, true, (84733/500000)⟩⟩, ⟨.polynomial 17, [42, 78, 83, 81, 84, 79, 60], ⟨456, true, (100019/500000)⟩⟩, ⟨.polynomial 19, [93, 72, 89, 82, 26, 76, 66], ⟨357, true, (35971/200000)⟩⟩, ⟨.polynomial 58, [41, 6, 38, 30, 12, 73, 53], ⟨279, true, (40017/250000)⟩⟩, ⟨.polynomial 59, [98, 15, 26, 86, 14, 2, 60], ⟨56, true, (87847/500000)⟩⟩, ⟨.polynomial 21, [99, 47, 32, 92, 98, 78, 69], ⟨257, true, (34993/250000)⟩⟩, ⟨.polynomial 60, [47, 74, 77, 34, 19, 76, 62], ⟨157, true, (53957/500000)⟩⟩, ⟨.polynomial 24, [98, 75, 28, 82, 32, 36, 59], ⟨79, true, (75467/500000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (75467/500000)⟩, ⟨157, true, (53957/500000)⟩, ⟨257, true, (34993/250000)⟩, ⟨56, true, (87847/500000)⟩, ⟨279, true, (40017/250000)⟩, ⟨357, true, (35971/200000)⟩, ⟨456, true, (100019/500000)⟩, ⟨568, true, (84733/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [10, 39, 78], ⟨14, true, (109931/250000)⟩⟩, ⟨.polynomial 61, [96, 40, 2], ⟨15, true, (91751/250000)⟩⟩, ⟨.polynomial 62, [5, 95, 9], ⟨58, true, (5477/12500)⟩⟩, ⟨.polynomial 29, [47, 19, 88], ⟨123, true, (38771/100000)⟩⟩, ⟨.polynomial 30, [95, 94, 10], ⟨245, true, (193019/500000)⟩⟩, ⟨.polynomial 67, [70, 96, 21], ⟨146, false, (616553/1000000)⟩⟩, ⟨.polynomial 31, [96, 95, 13], ⟨258, true, (177733/500000)⟩⟩, ⟨.polynomial 32, [9, 11, 44], ⟨259, true, (6679/15625)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (6679/15625)⟩, ⟨258, true, (177733/500000)⟩, ⟨146, false, (616553/1000000)⟩, ⟨245, true, (193019/500000)⟩, ⟨123, true, (38771/100000)⟩, ⟨58, true, (5477/12500)⟩, ⟨15, true, (91751/250000)⟩, ⟨14, true, (109931/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [33, 32], ⟨234, true, (717/5000)⟩⟩, ⟨.polynomial 65, [7], ⟨13, true, (91751/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 19, 106, 108, 105, 15, 91], ⟨567, true, (102849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 25, 14, 109, 42, 98, 91], ⟨468, true, (135439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [83, 13, 51, 107, 114, 7, 47], ⟨247, true, (184999/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 14, 52, 108, 113, 103, 29], ⟨267, true, (103419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [85, 15, 53, 109, 110, 20, 34], ⟨467, true, (1273/8000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 23, 108, 57, 118, 11, 107], ⟨236, true, (129399/1000000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (129399/1000000)⟩, ⟨467, true, (1273/8000)⟩, ⟨267, true, (103419/1000000)⟩, ⟨247, true, (184999/500000)⟩, ⟨468, true, (135439/1000000)⟩, ⟨567, true, (102849/1000000)⟩, ⟨13, true, (91751/250000)⟩, ⟨234, true, (717/5000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (129399/1000000)⟩, ⟨467, true, (1273/8000)⟩, ⟨267, true, (103419/1000000)⟩, ⟨247, true, (184999/500000)⟩, ⟨468, true, (135439/1000000)⟩, ⟨567, true, (102849/1000000)⟩, ⟨13, true, (91751/250000)⟩, ⟨234, true, (717/5000)⟩, ⟨259, true, (6679/15625)⟩, ⟨258, true, (177733/500000)⟩, ⟨146, false, (616553/1000000)⟩, ⟨245, true, (193019/500000)⟩, ⟨58, true, (5477/12500)⟩, ⟨15, true, (91751/250000)⟩, ⟨14, true, (109931/250000)⟩, ⟨79, true, (75467/500000)⟩, ⟨157, true, (53957/500000)⟩, ⟨257, true, (34993/250000)⟩, ⟨56, true, (87847/500000)⟩, ⟨279, true, (40017/250000)⟩, ⟨357, true, (35971/200000)⟩, ⟨456, true, (100019/500000)⟩, ⟨47, true, (90317/500000)⟩, ⟨149, true, (201/2000)⟩, ⟨139, true, (5203/40000)⟩, ⟨129, true, (102943/1000000)⟩, ⟨356, true, (20463/125000)⟩, ⟨138, true, (59841/500000)⟩, ⟨126, true, (83471/500000)⟩, ⟨569, true, (331767/1000000)⟩, ⟨146, true, (371107/1000000)⟩, ⟨247, false, (568811/1000000)⟩, ⟨37, true, (156227/500000)⟩, ⟨249, true, (71077/100000)⟩, ⟨124, true, (5869/8000)⟩, ⟨127, true, (53671/250000)⟩, ⟨27, true, (130369/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 35, 36, 40, 48, 50, 51, 52, 54, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 26, 69, 0, 36, 32, 74], ⟨67, true, (32057/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 65, 29, 1, 20, 63, 57], ⟨679, true, (2049/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [39, 65, 4, 2, 27, 26, 58], ⟨169, true, (50533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 24, 72, 73, 83, 17, 16], ⟨16, true, (177867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 34, 32, 74, 75, 70, 31], ⟨368, true, (95831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [50, 63, 40, 8, 50], ⟨127, false, (413497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 64, 41, 9, 13, 73], ⟨347, true, (213061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [52, 65, 42, 10, 18, 68], ⟨457, true, (11637/125000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (11637/125000)⟩, ⟨347, true, (213061/1000000)⟩, ⟨127, false, (413497/1000000)⟩, ⟨368, true, (95831/1000000)⟩, ⟨16, true, (177867/1000000)⟩, ⟨169, true, (50533/500000)⟩, ⟨679, true, (2049/20000)⟩, ⟨67, true, (32057/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 66, 43, 11, 41, 31], ⟨479, true, (1473/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 67, 44, 12, 17, 68, 66], ⟨579, true, (128487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [41, 11, 12, 80, 44, 45], ⟨126, true, (33697/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 2, 73, 4, 75, 41, 8], ⟨167, true, (126623/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 2, 74, 32, 18, 25, 85], ⟨17, true, (43399/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 1, 14, 71, 94, 93, 92], ⟨27, true, (131199/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 2, 15, 72, 73, 71, 43], ⟨579, true, (25803/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 13, 6, 16, 49, 4, 40], ⟨127, true, (218847/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (218847/1000000)⟩, ⟨579, true, (25803/200000)⟩, ⟨27, true, (131199/1000000)⟩, ⟨17, true, (43399/250000)⟩, ⟨167, true, (126623/1000000)⟩, ⟨126, true, (33697/200000)⟩, ⟨579, true, (128487/1000000)⟩, ⟨479, true, (1473/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [18, 4], ⟨124, true, (184223/250000)⟩⟩, ⟨.polynomial 38, [19, 15], ⟨249, true, (712719/1000000)⟩⟩, ⟨.polynomial 40, [95, 17, 81], ⟨37, true, (78557/250000)⟩⟩, ⟨.polynomial 41, [94, 91, 23], ⟨48, true, (321439/1000000)⟩⟩, ⟨.polynomial 42, [42, 35, 11], ⟨49, true, (7022/15625)⟩⟩, ⟨.polynomial 43, [95, 8, 37], ⟨15, true, (37451/100000)⟩⟩, ⟨.polynomial 46, [22, 11, 86], ⟨123, true, (97721/250000)⟩⟩, ⟨.polynomial 47, [23, 25, 86], ⟨237, true, (162909/500000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (162909/500000)⟩, ⟨123, true, (97721/250000)⟩, ⟨15, true, (37451/100000)⟩, ⟨49, true, (7022/15625)⟩, ⟨48, true, (321439/1000000)⟩, ⟨37, true, (78557/250000)⟩, ⟨249, true, (712719/1000000)⟩, ⟨124, true, (184223/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [69, 94, 13], ⟨146, false, (61501/100000)⟩⟩, ⟨.polynomial 48, [70, 9, 83], ⟨247, false, (70581/125000)⟩⟩, ⟨.polynomial 49, [43, 10, 42], ⟨125, true, (466733/1000000)⟩⟩, ⟨.polynomial 51, [44, 46, 12], ⟨259, true, (85811/200000)⟩⟩, ⟨.polynomial 52, [86, 29, 16], ⟨146, true, (94687/250000)⟩⟩, ⟨.polynomial 69, [45, 34, 17], ⟨156, true, (168693/500000)⟩⟩, ⟨.polynomial 53, [35, 15, 28], ⟨569, true, (167157/500000)⟩⟩, ⟨.polynomial 54, [112, 56, 111, 13, 76], ⟨29, true, (10839/100000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (10839/100000)⟩, ⟨569, true, (167157/500000)⟩, ⟨156, true, (168693/500000)⟩, ⟨146, true, (94687/250000)⟩, ⟨259, true, (85811/200000)⟩, ⟨125, true, (466733/1000000)⟩, ⟨247, false, (70581/125000)⟩, ⟨146, false, (61501/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨29, true, (10839/100000)⟩, ⟨569, true, (167157/500000)⟩, ⟨156, true, (168693/500000)⟩, ⟨146, true, (94687/250000)⟩, ⟨259, true, (85811/200000)⟩, ⟨125, true, (466733/1000000)⟩, ⟨247, false, (70581/125000)⟩, ⟨146, false, (61501/100000)⟩, ⟨237, true, (162909/500000)⟩, ⟨123, true, (97721/250000)⟩, ⟨15, true, (37451/100000)⟩, ⟨49, true, (7022/15625)⟩, ⟨48, true, (321439/1000000)⟩, ⟨37, true, (78557/250000)⟩, ⟨249, true, (712719/1000000)⟩, ⟨124, true, (184223/250000)⟩, ⟨127, true, (218847/1000000)⟩, ⟨579, true, (25803/200000)⟩, ⟨27, true, (131199/1000000)⟩, ⟨17, true, (43399/250000)⟩, ⟨457, true, (11637/125000)⟩, ⟨127, false, (413497/1000000)⟩, ⟨368, true, (95831/1000000)⟩, ⟨16, true, (177867/1000000)⟩, ⟨679, true, (2049/20000)⟩, ⟨236, true, (129399/1000000)⟩, ⟨267, true, (103419/1000000)⟩, ⟨247, true, (184999/500000)⟩, ⟨13, true, (91751/250000)⟩, ⟨258, true, (177733/500000)⟩, ⟨245, true, (193019/500000)⟩, ⟨58, true, (5477/12500)⟩, ⟨157, true, (53957/500000)⟩, ⟨56, true, (87847/500000)⟩, ⟨279, true, (40017/250000)⟩, ⟨149, true, (201/2000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 30, 32, 34, 35, 38, 41, 43, 44, 48, 50, 51, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [15, 26, 69, 16, 6], ⟨126, true, (171011/1000000)⟩⟩, ⟨.polynomial 70, [70, 35, 15, 27, 7], ⟨269, true, (156903/1000000)⟩⟩, ⟨.polynomial 56, [11, 67, 72, 68, 50], ⟨138, true, (60561/500000)⟩⟩, ⟨.polynomial 6, [82, 38, 75, 18, 54], ⟨129, true, (1616/15625)⟩⟩, ⟨.polynomial 7, [32, 60, 76, 68, 54], ⟨139, true, (65769/500000)⟩⟩, ⟨.polynomial 71, [32, 60, 39, 62, 26], ⟨479, true, (119217/1000000)⟩⟩, ⟨.polynomial 8, [20, 62, 2, 64, 47], ⟨149, true, (63/625)⟩⟩, ⟨.polynomial 57, [37, 26, 67, 25, 22, 80, 49], ⟨47, true, (23123/125000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (23123/125000)⟩, ⟨149, true, (63/625)⟩, ⟨479, true, (119217/1000000)⟩, ⟨139, true, (65769/500000)⟩, ⟨129, true, (1616/15625)⟩, ⟨138, true, (60561/500000)⟩, ⟨269, true, (156903/1000000)⟩, ⟨126, true, (171011/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 11, [74, 79, 11, 83, 71, 20, 57], ⟨346, true, (36091/250000)⟩⟩, ⟨.polynomial 72, [73, 80, 11, 84, 72, 40, 58], ⟨356, true, (663/4000)⟩⟩, ⟨.polynomial 13, [73, 39, 32, 15, 7, 78, 57], ⟨168, true, (59131/500000)⟩⟩, ⟨.polynomial 16, [44, 8, 82, 75, 42, 74, 63], ⟨568, true, (10863/62500)⟩⟩, ⟨.polynomial 17, [42, 75, 80, 78, 81, 76, 58], ⟨456, true, (100131/500000)⟩⟩, ⟨.polynomial 19, [90, 70, 86, 79, 26, 73, 64], ⟨357, true, (90073/500000)⟩⟩, ⟨.polynomial 58, [40, 7, 38, 29, 12, 71, 21], ⟨279, true, (16343/100000)⟩⟩, ⟨.polynomial 59, [95, 16, 26, 83, 15, 2, 58], ⟨56, true, (35773/200000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (35773/200000)⟩, ⟨279, true, (16343/100000)⟩, ⟨357, true, (90073/500000)⟩, ⟨456, true, (100131/500000)⟩, ⟨568, true, (10863/62500)⟩, ⟨168, true, (59131/500000)⟩, ⟨356, true, (663/4000)⟩, ⟨346, true, (36091/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [96, 48, 31, 89, 95, 36, 67], ⟨257, true, (71247/500000)⟩⟩, ⟨.polynomial 60, [47, 72, 75, 33, 21, 74, 60], ⟨157, true, (21941/200000)⟩⟩, ⟨.polynomial 24, [95, 73, 28, 79, 46, 35, 57], ⟨79, true, (154513/1000000)⟩⟩, ⟨.polynomial 26, [11, 38, 76], ⟨14, true, (22579/50000)⟩⟩, ⟨.polynomial 73, [12, 1, 14], ⟨49, true, (229357/500000)⟩⟩, ⟨.polynomial 61, [94, 40, 3], ⟨15, true, (376301/1000000)⟩⟩, ⟨.polynomial 62, [6, 93, 10], ⟨58, true, (445673/1000000)⟩⟩, ⟨.polynomial 29, [48, 22, 86], ⟨123, true, (39341/100000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (39341/100000)⟩, ⟨58, true, (445673/1000000)⟩, ⟨15, true, (376301/1000000)⟩, ⟨49, true, (229357/500000)⟩, ⟨14, true, (22579/50000)⟩, ⟨79, true, (154513/1000000)⟩, ⟨157, true, (21941/200000)⟩, ⟨257, true, (71247/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [93, 92, 11], ⟨245, true, (193131/500000)⟩⟩, ⟨.polynomial 67, [69, 94, 24], ⟨146, false, (153121/250000)⟩⟩, ⟨.polynomial 31, [94, 93, 14], ⟨258, true, (5622/15625)⟩⟩, ⟨.polynomial 32, [10, 12, 44], ⟨259, true, (434939/1000000)⟩⟩, ⟨.polynomial 64, [36, 34], ⟨234, true, (145981/1000000)⟩⟩, ⟨.polynomial 65, [7], ⟨13, true, (376301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 21, 104, 106, 103, 16, 50], ⟨567, true, (102893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 21, 15, 107, 43, 96, 90], ⟨468, true, (136199/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (136199/1000000)⟩, ⟨567, true, (102893/1000000)⟩, ⟨13, true, (376301/1000000)⟩, ⟨234, true, (145981/1000000)⟩, ⟨259, true, (434939/1000000)⟩, ⟨258, true, (5622/15625)⟩, ⟨146, false, (153121/250000)⟩, ⟨245, true, (193131/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨468, true, (136199/1000000)⟩, ⟨567, true, (102893/1000000)⟩, ⟨13, true, (376301/1000000)⟩, ⟨234, true, (145981/1000000)⟩, ⟨259, true, (434939/1000000)⟩, ⟨258, true, (5622/15625)⟩, ⟨146, false, (153121/250000)⟩, ⟨245, true, (193131/500000)⟩, ⟨123, true, (39341/100000)⟩, ⟨58, true, (445673/1000000)⟩, ⟨15, true, (376301/1000000)⟩, ⟨49, true, (229357/500000)⟩, ⟨14, true, (22579/50000)⟩, ⟨157, true, (21941/200000)⟩, ⟨257, true, (71247/500000)⟩, ⟨56, true, (35773/200000)⟩, ⟨279, true, (16343/100000)⟩, ⟨357, true, (90073/500000)⟩, ⟨456, true, (100131/500000)⟩, ⟨168, true, (59131/500000)⟩, ⟨356, true, (663/4000)⟩, ⟨149, true, (63/625)⟩, ⟨479, true, (119217/1000000)⟩, ⟨139, true, (65769/500000)⟩, ⟨129, true, (1616/15625)⟩, ⟨138, true, (60561/500000)⟩, ⟨126, true, (171011/1000000)⟩, ⟨569, true, (167157/500000)⟩, ⟨146, true, (94687/250000)⟩, ⟨247, false, (70581/125000)⟩, ⟨37, true, (78557/250000)⟩, ⟨124, true, (184223/250000)⟩, ⟨127, true, (218847/1000000)⟩, ⟨27, true, (131199/1000000)⟩, ⟨17, true, (43399/250000)⟩, ⟨16, true, (177867/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (624107/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 33, 35, 38, 45, 47, 48, 50, 51, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 13, 34, 73, 80, 7, 31], ⟨247, true, (74347/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 14, 35, 74, 79, 69, 27], ⟨267, true, (12999/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 15, 36, 75, 76, 20, 30], ⟨467, true, (80739/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 22, 74, 38, 84, 11, 73], ⟨236, true, (130103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 24, 72, 0, 37, 34, 77], ⟨67, true, (128731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 68, 31, 1, 21, 66, 60], ⟨679, true, (25731/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [42, 68, 4, 2, 30, 29, 61], ⟨169, true, (25359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 25, 75, 76, 86, 19, 17], ⟨16, true, (180759/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (180759/1000000)⟩, ⟨169, true, (25359/250000)⟩, ⟨679, true, (25731/250000)⟩, ⟨67, true, (128731/1000000)⟩, ⟨236, true, (130103/1000000)⟩, ⟨467, true, (80739/500000)⟩, ⟨267, true, (12999/125000)⟩, ⟨247, true, (74347/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 36, 34, 77, 78, 73, 33], ⟨368, true, (95983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [53, 66, 41, 8, 53], ⟨127, false, (5147/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 67, 42, 9, 13, 76], ⟨347, true, (214263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [55, 68, 43, 10, 18, 71], ⟨457, true, (23341/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 69, 44, 11, 16, 70, 68], ⟨579, true, (129281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [42, 10, 11, 82, 44, 45], ⟨126, true, (171759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 36, 75, 3, 77, 42, 7], ⟨167, true, (63799/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [53, 2, 76, 32, 17, 25, 87], ⟨17, true, (17663/100000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (17663/100000)⟩, ⟨167, true, (63799/500000)⟩, ⟨126, true, (171759/1000000)⟩, ⟨579, true, (129281/1000000)⟩, ⟨457, true, (23341/250000)⟩, ⟨347, true, (214263/1000000)⟩, ⟨127, false, (5147/12500)⟩, ⟨368, true, (95983/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 1, 13, 73, 96, 95, 94], ⟨27, true, (131749/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 2, 14, 74, 75, 73, 44], ⟨579, true, (129641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 12, 40, 15, 49, 4, 42], ⟨127, true, (44189/200000)⟩⟩, ⟨.polynomial 37, [17, 4], ⟨124, true, (18461/25000)⟩⟩, ⟨.polynomial 38, [18, 14], ⟨249, true, (356883/500000)⟩⟩, ⟨.polynomial 40, [97, 16, 83], ⟨37, true, (314731/1000000)⟩⟩, ⟨.polynomial 41, [96, 93, 22], ⟨48, true, (322199/1000000)⟩⟩, ⟨.polynomial 43, [96, 7, 36], ⟨15, true, (75867/200000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (75867/200000)⟩, ⟨48, true, (322199/1000000)⟩, ⟨37, true, (314731/1000000)⟩, ⟨249, true, (356883/500000)⟩, ⟨124, true, (18461/25000)⟩, ⟨127, true, (44189/200000)⟩, ⟨579, true, (129641/1000000)⟩, ⟨27, true, (131749/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [20, 10, 87], ⟨123, true, (197431/500000)⟩⟩, ⟨.polynomial 47, [21, 23, 87], ⟨237, true, (65419/200000)⟩⟩, ⟨.polynomial 68, [70, 95, 12], ⟨146, false, (76467/125000)⟩⟩, ⟨.polynomial 48, [71, 8, 84], ⟨247, false, (11251/20000)⟩⟩, ⟨.polynomial 49, [42, 9, 41], ⟨125, true, (59143/125000)⟩⟩, ⟨.polynomial 51, [43, 45, 11], ⟨259, true, (87113/200000)⟩⟩, ⟨.polynomial 52, [87, 27, 15], ⟨146, true, (95519/250000)⟩⟩, ⟨.polynomial 69, [44, 32, 16], ⟨156, true, (85049/250000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (85049/250000)⟩, ⟨146, true, (95519/250000)⟩, ⟨259, true, (87113/200000)⟩, ⟨125, true, (59143/125000)⟩, ⟨247, false, (11251/20000)⟩, ⟨146, false, (76467/125000)⟩, ⟨237, true, (65419/200000)⟩, ⟨123, true, (197431/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨156, true, (85049/250000)⟩, ⟨146, true, (95519/250000)⟩, ⟨259, true, (87113/200000)⟩, ⟨125, true, (59143/125000)⟩, ⟨247, false, (11251/20000)⟩, ⟨146, false, (76467/125000)⟩, ⟨237, true, (65419/200000)⟩, ⟨123, true, (197431/500000)⟩, ⟨15, true, (75867/200000)⟩, ⟨48, true, (322199/1000000)⟩, ⟨37, true, (314731/1000000)⟩, ⟨249, true, (356883/500000)⟩, ⟨124, true, (18461/25000)⟩, ⟨127, true, (44189/200000)⟩, ⟨579, true, (129641/1000000)⟩, ⟨27, true, (131749/1000000)⟩, ⟨17, true, (17663/100000)⟩, ⟨457, true, (23341/250000)⟩, ⟨127, false, (5147/12500)⟩, ⟨368, true, (95983/1000000)⟩, ⟨16, true, (180759/1000000)⟩, ⟨679, true, (25731/250000)⟩, ⟨236, true, (130103/1000000)⟩, ⟨467, true, (80739/500000)⟩, ⟨267, true, (12999/125000)⟩, ⟨247, true, (74347/200000)⟩, ⟨567, true, (102893/1000000)⟩, ⟨13, true, (376301/1000000)⟩, ⟨258, true, (5622/15625)⟩, ⟨245, true, (193131/500000)⟩, ⟨58, true, (445673/1000000)⟩, ⟨49, true, (229357/500000)⟩, ⟨157, true, (21941/200000)⟩, ⟨56, true, (35773/200000)⟩, ⟨279, true, (16343/100000)⟩, ⟨149, true, (63/625)⟩, ⟨129, true, (1616/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 37, 39, 41, 43, 45, 47, 48, 53, 56, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [26, 14, 21], ⟨569, true, (167729/500000)⟩⟩, ⟨.polynomial 54, [81, 37, 80, 12, 45], ⟨29, true, (21731/200000)⟩⟩, ⟨.polynomial 55, [14, 26, 71, 15, 6], ⟨126, true, (173033/1000000)⟩⟩, ⟨.polynomial 70, [72, 37, 14, 27, 7], ⟨269, true, (158963/1000000)⟩⟩, ⟨.polynomial 56, [11, 69, 74, 70, 52], ⟨138, true, (60841/500000)⟩⟩, ⟨.polynomial 6, [84, 40, 77, 17, 56], ⟨129, true, (25913/250000)⟩⟩, ⟨.polynomial 7, [33, 62, 78, 70, 56], ⟨139, true, (8303/62500)⟩⟩, ⟨.polynomial 71, [32, 62, 41, 64, 25], ⟨479, true, (15109/125000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (15109/125000)⟩, ⟨139, true, (8303/62500)⟩, ⟨129, true, (25913/250000)⟩, ⟨138, true, (60841/500000)⟩, ⟨269, true, (158963/1000000)⟩, ⟨126, true, (173033/1000000)⟩, ⟨29, true, (21731/200000)⟩, ⟨569, true, (167729/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 8, [19, 64, 2, 66, 49], ⟨149, true, (100957/1000000)⟩⟩, ⟨.polynomial 57, [38, 25, 69, 24, 21, 82, 51], ⟨47, true, (186719/1000000)⟩⟩, ⟨.polynomial 11, [76, 81, 11, 85, 73, 19, 59], ⟨346, true, (144869/1000000)⟩⟩, ⟨.polynomial 72, [75, 82, 11, 86, 74, 41, 60], ⟨356, true, (6681/40000)⟩⟩, ⟨.polynomial 13, [75, 40, 31, 15, 7, 80, 59], ⟨168, true, (119779/1000000)⟩⟩, ⟨.polynomial 16, [46, 8, 84, 77, 43, 76, 65], ⟨568, true, (175601/1000000)⟩⟩, ⟨.polynomial 17, [43, 77, 82, 80, 83, 78, 60], ⟨456, true, (100147/500000)⟩⟩, ⟨.polynomial 19, [92, 72, 88, 81, 25, 75, 66], ⟨357, true, (45057/250000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (45057/250000)⟩, ⟨456, true, (100147/500000)⟩, ⟨568, true, (175601/1000000)⟩, ⟨168, true, (119779/1000000)⟩, ⟨356, true, (6681/40000)⟩, ⟨346, true, (144869/1000000)⟩, ⟨47, true, (186719/1000000)⟩, ⟨149, true, (100957/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [40, 7, 37, 28, 12, 73, 21], ⟨279, true, (16557/100000)⟩⟩, ⟨.polynomial 59, [97, 16, 48, 85, 15, 2, 60], ⟨56, true, (90141/500000)⟩⟩, ⟨.polynomial 21, [98, 50, 30, 91, 97, 35, 69], ⟨257, true, (71691/500000)⟩⟩, ⟨.polynomial 60, [48, 74, 77, 32, 21, 76, 62], ⟨157, true, (55321/500000)⟩⟩, ⟨.polynomial 24, [97, 75, 28, 81, 47, 34, 59], ⟨79, true, (78331/500000)⟩⟩, ⟨.polynomial 26, [11, 37, 78], ⟨14, true, (456349/1000000)⟩⟩, ⟨.polynomial 73, [12, 1, 14], ⟨49, true, (464253/1000000)⟩⟩, ⟨.polynomial 61, [96, 39, 3], ⟨15, true, (23767/62500)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (23767/62500)⟩, ⟨49, true, (464253/1000000)⟩, ⟨14, true, (456349/1000000)⟩, ⟨79, true, (78331/500000)⟩, ⟨157, true, (55321/500000)⟩, ⟨257, true, (71691/500000)⟩, ⟨56, true, (90141/500000)⟩, ⟨279, true, (16557/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [6, 95, 10], ⟨58, true, (448883/1000000)⟩⟩, ⟨.polynomial 29, [47, 22, 88], ⟨123, true, (49517/125000)⟩⟩, ⟨.polynomial 30, [95, 94, 11], ⟨245, true, (193147/500000)⟩⟩, ⟨.polynomial 67, [71, 96, 24], ⟨146, false, (305231/500000)⟩⟩, ⟨.polynomial 31, [96, 95, 14], ⟨258, true, (361601/1000000)⟩⟩, ⟨.polynomial 32, [10, 12, 43], ⟨259, true, (438593/1000000)⟩⟩, ⟨.polynomial 35, [53, 22, 51], ⟨469, true, (192637/500000)⟩⟩, ⟨.polynomial 64, [37, 35], ⟨234, true, (18403/125000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (18403/125000)⟩, ⟨469, true, (192637/500000)⟩, ⟨259, true, (438593/1000000)⟩, ⟨258, true, (361601/1000000)⟩, ⟨146, false, (305231/500000)⟩, ⟨245, true, (193147/500000)⟩, ⟨123, true, (49517/125000)⟩, ⟨58, true, (448883/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [8], ⟨13, true, (23767/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [87, 22, 107, 109, 106, 17, 50], ⟨567, true, (102933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [87, 22, 16, 110, 43, 99, 93], ⟨468, true, (34169/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [85, 15, 51, 108, 115, 8, 47], ⟨247, true, (186227/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [86, 16, 52, 109, 114, 104, 33], ⟨267, true, (104277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [87, 17, 53, 110, 111, 22, 38], ⟨467, true, (10153/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [87, 25, 109, 58, 119, 12, 108], ⟨236, true, (130439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [86, 27, 107, 0, 54, 49, 112], ⟨67, true, (6449/50000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (6449/50000)⟩, ⟨236, true, (130439/1000000)⟩, ⟨467, true, (10153/62500)⟩, ⟨267, true, (104277/1000000)⟩, ⟨247, true, (186227/500000)⟩, ⟨468, true, (34169/250000)⟩, ⟨567, true, (102933/1000000)⟩, ⟨13, true, (23767/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨67, true, (6449/50000)⟩, ⟨236, true, (130439/1000000)⟩, ⟨467, true, (10153/62500)⟩, ⟨267, true, (104277/1000000)⟩, ⟨247, true, (186227/500000)⟩, ⟨468, true, (34169/250000)⟩, ⟨567, true, (102933/1000000)⟩, ⟨13, true, (23767/62500)⟩, ⟨234, true, (18403/125000)⟩, ⟨469, true, (192637/500000)⟩, ⟨259, true, (438593/1000000)⟩, ⟨258, true, (361601/1000000)⟩, ⟨146, false, (305231/500000)⟩, ⟨245, true, (193147/500000)⟩, ⟨58, true, (448883/1000000)⟩, ⟨15, true, (23767/62500)⟩, ⟨49, true, (464253/1000000)⟩, ⟨14, true, (456349/1000000)⟩, ⟨157, true, (55321/500000)⟩, ⟨257, true, (71691/500000)⟩, ⟨56, true, (90141/500000)⟩, ⟨279, true, (16557/100000)⟩, ⟨357, true, (45057/250000)⟩, ⟨456, true, (100147/500000)⟩, ⟨149, true, (100957/1000000)⟩, ⟨479, true, (15109/125000)⟩, ⟨139, true, (8303/62500)⟩, ⟨129, true, (25913/250000)⟩, ⟨138, true, (60841/500000)⟩, ⟨126, true, (173033/1000000)⟩, ⟨569, true, (167729/500000)⟩, ⟨146, true, (95519/250000)⟩, ⟨247, false, (11251/20000)⟩, ⟨249, true, (356883/500000)⟩, ⟨124, true, (18461/25000)⟩, ⟨127, true, (44189/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 31, 32, 33, 34, 35, 37, 39, 41, 44, 51, 52, 53, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 62, 29, 1, 21, 60, 54], ⟨679, true, (4129/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [37, 62, 4, 2, 28, 27, 55], ⟨169, true, (50861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 25, 69, 70, 80, 19, 17], ⟨16, true, (90977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 34, 32, 71, 72, 67, 31], ⟨368, true, (96043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [47, 60, 39, 8, 47], ⟨127, false, (411041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [48, 61, 40, 9, 13, 70], ⟨347, true, (10739/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [49, 62, 41, 10, 19, 65], ⟨457, true, (93469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 63, 42, 11, 17, 64, 62], ⟨579, true, (32417/250000)⟩⟩]
def state40 : List Endpoint := [⟨579, true, (32417/250000)⟩, ⟨457, true, (93469/1000000)⟩, ⟨347, true, (10739/50000)⟩, ⟨127, false, (411041/1000000)⟩, ⟨368, true, (96043/1000000)⟩, ⟨16, true, (90977/500000)⟩, ⟨169, true, (50861/500000)⟩, ⟨679, true, (4129/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 10, 11, 76, 42, 43], ⟨126, true, (173407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 11, 12, 77, 42, 30], ⟨269, true, (79839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [52, 19, 0, 78, 52], ⟨469, false, (623817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 36, 71, 5, 73, 42, 9], ⟨167, true, (25611/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 4, 72, 34, 19, 27, 83], ⟨17, true, (177949/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 15, 69, 92, 91, 90], ⟨27, true, (8251/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 16, 70, 71, 69, 44], ⟨579, true, (8121/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 14, 40, 17, 49, 6, 42], ⟨127, true, (3472/15625)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (3472/15625)⟩, ⟨579, true, (8121/62500)⟩, ⟨27, true, (8251/62500)⟩, ⟨17, true, (177949/1000000)⟩, ⟨167, true, (25611/200000)⟩, ⟨469, false, (623817/1000000)⟩, ⟨269, true, (79839/500000)⟩, ⟨126, true, (173407/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [19, 4], ⟨124, true, (369591/500000)⟩⟩, ⟨.polynomial 38, [20, 16], ⟨249, true, (44647/62500)⟩⟩, ⟨.polynomial 40, [93, 18, 79], ⟨37, true, (15749/50000)⟩⟩, ⟨.polynomial 41, [92, 89, 24], ⟨48, true, (80669/250000)⟩⟩, ⟨.polynomial 43, [92, 7, 38], ⟨15, true, (381591/1000000)⟩⟩, ⟨.polynomial 46, [22, 12, 83], ⟨123, true, (198423/500000)⟩⟩, ⟨.polynomial 47, [23, 25, 83], ⟨237, true, (81929/250000)⟩⟩, ⟨.polynomial 68, [66, 91, 14], ⟨146, false, (76261/125000)⟩⟩]
def state42 : List Endpoint := [⟨146, false, (76261/125000)⟩, ⟨237, true, (81929/250000)⟩, ⟨123, true, (198423/500000)⟩, ⟨15, true, (381591/1000000)⟩, ⟨48, true, (80669/250000)⟩, ⟨37, true, (15749/50000)⟩, ⟨249, true, (44647/62500)⟩, ⟨124, true, (369591/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 48, [67, 8, 80], ⟨247, false, (561287/1000000)⟩⟩, ⟨.polynomial 49, [44, 9, 43], ⟨125, true, (59529/125000)⟩⟩, ⟨.polynomial 51, [45, 47, 11], ⟨259, true, (54861/125000)⟩⟩, ⟨.polynomial 52, [83, 29, 15], ⟨146, true, (383503/1000000)⟩⟩, ⟨.polynomial 69, [46, 34, 16], ⟨156, true, (34163/100000)⟩⟩, ⟨.polynomial 53, [35, 14, 28], ⟨569, true, (168047/500000)⟩⟩, ⟨.polynomial 54, [109, 57, 108, 12, 73], ⟨29, true, (108789/1000000)⟩⟩, ⟨.polynomial 55, [14, 34, 99, 15, 6], ⟨126, true, (2721/15625)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (2721/15625)⟩, ⟨29, true, (108789/1000000)⟩, ⟨569, true, (168047/500000)⟩, ⟨156, true, (34163/100000)⟩, ⟨146, true, (383503/1000000)⟩, ⟨259, true, (54861/125000)⟩, ⟨125, true, (59529/125000)⟩, ⟨247, false, (561287/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 70, [100, 53, 14, 35, 7], ⟨269, true, (160147/1000000)⟩⟩, ⟨.polynomial 56, [11, 97, 102, 98, 80], ⟨138, true, (60981/500000)⟩⟩, ⟨.polynomial 6, [112, 58, 105, 17, 84], ⟨129, true, (103763/1000000)⟩⟩, ⟨.polynomial 7, [42, 90, 106, 98, 84], ⟨139, true, (4169/31250)⟩⟩, ⟨.polynomial 71, [40, 90, 57, 92, 31], ⟨479, true, (12173/100000)⟩⟩, ⟨.polynomial 8, [19, 92, 2, 94, 77], ⟨149, true, (101043/1000000)⟩⟩, ⟨.polynomial 57, [51, 25, 97, 24, 21, 110, 79], ⟨47, true, (187471/1000000)⟩⟩, ⟨.polynomial 11, [104, 109, 11, 113, 101, 19, 87], ⟨346, true, (9069/62500)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (9069/62500)⟩, ⟨47, true, (187471/1000000)⟩, ⟨149, true, (101043/1000000)⟩, ⟨479, true, (12173/100000)⟩, ⟨139, true, (4169/31250)⟩, ⟨129, true, (103763/1000000)⟩, ⟨138, true, (60981/500000)⟩, ⟨269, true, (160147/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨346, true, (9069/62500)⟩, ⟨47, true, (187471/1000000)⟩, ⟨149, true, (101043/1000000)⟩, ⟨479, true, (12173/100000)⟩, ⟨139, true, (4169/31250)⟩, ⟨129, true, (103763/1000000)⟩, ⟨138, true, (60981/500000)⟩, ⟨269, true, (160147/1000000)⟩, ⟨126, true, (2721/15625)⟩, ⟨29, true, (108789/1000000)⟩, ⟨569, true, (168047/500000)⟩, ⟨156, true, (34163/100000)⟩, ⟨146, true, (383503/1000000)⟩, ⟨259, true, (54861/125000)⟩, ⟨125, true, (59529/125000)⟩, ⟨247, false, (561287/1000000)⟩, ⟨146, false, (76261/125000)⟩, ⟨237, true, (81929/250000)⟩, ⟨15, true, (381591/1000000)⟩, ⟨48, true, (80669/250000)⟩, ⟨37, true, (15749/50000)⟩, ⟨249, true, (44647/62500)⟩, ⟨124, true, (369591/500000)⟩, ⟨127, true, (3472/15625)⟩, ⟨579, true, (8121/62500)⟩, ⟨27, true, (8251/62500)⟩, ⟨17, true, (177949/1000000)⟩, ⟨457, true, (93469/1000000)⟩, ⟨368, true, (96043/1000000)⟩, ⟨16, true, (90977/500000)⟩, ⟨679, true, (4129/40000)⟩, ⟨236, true, (130439/1000000)⟩, ⟨467, true, (10153/62500)⟩, ⟨267, true, (104277/1000000)⟩, ⟨13, true, (23767/62500)⟩, ⟨258, true, (361601/1000000)⟩, ⟨245, true, (193147/500000)⟩, ⟨58, true, (448883/1000000)⟩, ⟨49, true, (464253/1000000)⟩, ⟨157, true, (55321/500000)⟩, ⟨56, true, (90141/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 36, 37, 39, 41, 42, 43, 47, 51, 53, 54, 56, 58, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [68, 75, 11, 79, 67, 37, 53], ⟨356, true, (167599/1000000)⟩⟩, ⟨.polynomial 13, [68, 36, 29, 15, 7, 73, 52], ⟨168, true, (60233/500000)⟩⟩, ⟨.polynomial 16, [42, 8, 77, 70, 39, 69, 58], ⟨568, true, (176391/1000000)⟩⟩, ⟨.polynomial 17, [39, 70, 75, 73, 76, 71, 53], ⟨456, true, (200299/1000000)⟩⟩, ⟨.polynomial 19, [85, 65, 81, 74, 24, 68, 59], ⟨357, true, (180269/1000000)⟩⟩, ⟨.polynomial 58, [38, 7, 35, 27, 12, 66, 21], ⟨279, true, (667/4000)⟩⟩, ⟨.polynomial 59, [90, 16, 44, 78, 15, 2, 53], ⟨56, true, (181103/1000000)⟩⟩, ⟨.polynomial 21, [91, 46, 29, 84, 90, 34, 62], ⟨257, true, (71917/500000)⟩⟩]
def state45 : List Endpoint := [⟨257, true, (71917/500000)⟩, ⟨56, true, (181103/1000000)⟩, ⟨279, true, (667/4000)⟩, ⟨357, true, (180269/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨568, true, (176391/1000000)⟩, ⟨168, true, (60233/500000)⟩, ⟨356, true, (167599/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [44, 67, 70, 31, 21, 69, 55], ⟨157, true, (27783/250000)⟩⟩, ⟨.polynomial 24, [90, 68, 27, 74, 43, 33, 52], ⟨79, true, (157617/1000000)⟩⟩, ⟨.polynomial 26, [11, 36, 71], ⟨14, true, (22921/50000)⟩⟩, ⟨.polynomial 73, [12, 1, 14], ⟨49, true, (233409/500000)⟩⟩, ⟨.polynomial 61, [89, 38, 3], ⟨15, true, (382081/1000000)⟩⟩, ⟨.polynomial 62, [6, 88, 10], ⟨58, true, (225247/500000)⟩⟩, ⟨.polynomial 29, [45, 22, 81], ⟨123, true, (397583/1000000)⟩⟩, ⟨.polynomial 30, [88, 87, 11], ⟨245, true, (386299/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (386299/1000000)⟩, ⟨123, true, (397583/1000000)⟩, ⟨58, true, (225247/500000)⟩, ⟨15, true, (382081/1000000)⟩, ⟨49, true, (233409/500000)⟩, ⟨14, true, (22921/50000)⟩, ⟨79, true, (157617/1000000)⟩, ⟨157, true, (27783/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [64, 89, 24], ⟨146, false, (609351/1000000)⟩⟩, ⟨.polynomial 31, [89, 88, 14], ⟨258, true, (362391/1000000)⟩⟩, ⟨.polynomial 35, [50, 21, 48], ⟨469, true, (387403/1000000)⟩⟩, ⟨.polynomial 64, [36, 34], ⟨234, true, (36977/250000)⟩⟩, ⟨.polynomial 65, [7], ⟨13, true, (382081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 21, 99, 101, 98, 16, 48], ⟨567, true, (102949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 21, 15, 102, 41, 91, 85], ⟨468, true, (136917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 14, 49, 100, 107, 7, 45], ⟨247, true, (14911/40000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (14911/40000)⟩, ⟨468, true, (136917/1000000)⟩, ⟨567, true, (102949/1000000)⟩, ⟨13, true, (382081/1000000)⟩, ⟨234, true, (36977/250000)⟩, ⟨469, true, (387403/1000000)⟩, ⟨258, true, (362391/1000000)⟩, ⟨146, false, (609351/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 15, 50, 101, 106, 96, 32], ⟨267, true, (52217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 16, 51, 102, 103, 21, 37], ⟨467, true, (32573/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 24, 101, 55, 111, 11, 100], ⟨236, true, (65309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [78, 26, 99, 0, 52, 47, 104], ⟨67, true, (1291/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 95, 36, 1, 22, 93, 87], ⟨679, true, (3231/31250)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [70, 95, 4, 2, 34, 33, 88], ⟨169, true, (101849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [79, 26, 102, 103, 113, 19, 17], ⟨16, true, (45621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 43, 39, 104, 105, 100, 37], ⟨368, true, (12009/125000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (12009/125000)⟩, ⟨16, true, (45621/250000)⟩, ⟨169, true, (101849/1000000)⟩, ⟨679, true, (3231/31250)⟩, ⟨67, true, (1291/10000)⟩, ⟨236, true, (65309/500000)⟩, ⟨467, true, (32573/200000)⟩, ⟨267, true, (52217/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨368, true, (12009/125000)⟩, ⟨16, true, (45621/250000)⟩, ⟨169, true, (101849/1000000)⟩, ⟨679, true, (3231/31250)⟩, ⟨67, true, (1291/10000)⟩, ⟨236, true, (65309/500000)⟩, ⟨467, true, (32573/200000)⟩, ⟨267, true, (52217/500000)⟩, ⟨247, true, (14911/40000)⟩, ⟨468, true, (136917/1000000)⟩, ⟨567, true, (102949/1000000)⟩, ⟨13, true, (382081/1000000)⟩, ⟨234, true, (36977/250000)⟩, ⟨469, true, (387403/1000000)⟩, ⟨258, true, (362391/1000000)⟩, ⟨146, false, (609351/1000000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨58, true, (225247/500000)⟩, ⟨15, true, (382081/1000000)⟩, ⟨49, true, (233409/500000)⟩, ⟨157, true, (27783/250000)⟩, ⟨257, true, (71917/500000)⟩, ⟨56, true, (181103/1000000)⟩, ⟨279, true, (667/4000)⟩, ⟨357, true, (180269/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨149, true, (101043/1000000)⟩, ⟨479, true, (12173/100000)⟩, ⟨129, true, (103763/1000000)⟩, ⟨569, true, (168047/500000)⟩, ⟨146, true, (383503/1000000)⟩, ⟨247, false, (561287/1000000)⟩, ⟨249, true, (44647/62500)⟩, ⟨124, true, (369591/500000)⟩, ⟨127, true, (3472/15625)⟩, ⟨579, true, (8121/62500)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 27, 28, 34, 35, 37, 42, 44, 47, 53, 54, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [43, 56, 34, 8, 43], ⟨127, false, (2567/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [44, 57, 35, 9, 13, 66], ⟨347, true, (13439/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [45, 58, 36, 10, 18, 61], ⟨457, true, (18703/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [34, 9, 10, 71, 36, 37], ⟨126, true, (174351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [35, 10, 11, 72, 36, 27], ⟨269, true, (80271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [47, 18, 0, 73, 47], ⟨469, false, (622953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 33, 66, 4, 68, 36, 8], ⟨167, true, (128253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 42, 67, 31, 18, 25, 78], ⟨17, true, (178587/1000000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (178587/1000000)⟩, ⟨167, true, (128253/1000000)⟩, ⟨469, false, (622953/1000000)⟩, ⟨269, true, (80271/500000)⟩, ⟨126, true, (174351/1000000)⟩, ⟨457, true, (18703/200000)⟩, ⟨347, true, (13439/62500)⟩, ⟨127, false, (2567/6250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 1, 14, 64, 87, 86, 85], ⟨27, true, (33037/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 2, 15, 65, 66, 64, 38], ⟨579, true, (130101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 37, 16, 43, 6, 38], ⟨127, true, (223017/1000000)⟩⟩, ⟨.polynomial 37, [18, 4], ⟨124, true, (739537/1000000)⟩⟩, ⟨.polynomial 38, [19, 15], ⟨249, true, (178669/250000)⟩⟩, ⟨.polynomial 40, [88, 17, 74], ⟨37, true, (3151/10000)⟩⟩, ⟨.polynomial 41, [87, 84, 23], ⟨48, true, (322917/1000000)⟩⟩, ⟨.polynomial 43, [87, 7, 35], ⟨15, true, (382719/1000000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (382719/1000000)⟩, ⟨48, true, (322917/1000000)⟩, ⟨37, true, (3151/10000)⟩, ⟨249, true, (178669/250000)⟩, ⟨124, true, (739537/1000000)⟩, ⟨127, true, (223017/1000000)⟩, ⟨579, true, (130101/1000000)⟩, ⟨27, true, (33037/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [21, 12, 78], ⟨123, true, (397969/1000000)⟩⟩, ⟨.polynomial 47, [22, 24, 78], ⟨237, true, (82013/250000)⟩⟩, ⟨.polynomial 68, [61, 86, 14], ⟨146, false, (76143/125000)⟩⟩, ⟨.polynomial 48, [62, 8, 75], ⟨247, false, (280239/500000)⟩⟩, ⟨.polynomial 49, [41, 9, 40], ⟨125, true, (477983/1000000)⟩⟩, ⟨.polynomial 51, [42, 44, 11], ⟨259, true, (88137/200000)⟩⟩, ⟨.polynomial 52, [78, 28, 15], ⟨146, true, (192059/500000)⟩⟩, ⟨.polynomial 69, [43, 33, 16], ⟨156, true, (171167/500000)⟩⟩]
def state51 : List Endpoint := [⟨156, true, (171167/500000)⟩, ⟨146, true, (192059/500000)⟩, ⟨259, true, (88137/200000)⟩, ⟨125, true, (477983/1000000)⟩, ⟨247, false, (280239/500000)⟩, ⟨146, false, (76143/125000)⟩, ⟨237, true, (82013/250000)⟩, ⟨123, true, (397969/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [34, 14, 27], ⟨569, true, (168221/500000)⟩⟩, ⟨.polynomial 54, [104, 53, 103, 12, 68], ⟨29, true, (108859/1000000)⟩⟩, ⟨.polynomial 55, [14, 33, 94, 15, 6], ⟨126, true, (174803/1000000)⟩⟩, ⟨.polynomial 70, [95, 50, 14, 34, 7], ⟨269, true, (80417/500000)⟩⟩, ⟨.polynomial 56, [11, 92, 97, 93, 75], ⟨138, true, (3053/25000)⟩⟩, ⟨.polynomial 6, [107, 55, 100, 17, 79], ⟨129, true, (51909/500000)⟩⟩, ⟨.polynomial 7, [41, 85, 101, 93, 79], ⟨139, true, (133663/1000000)⟩⟩, ⟨.polynomial 71, [39, 85, 54, 87, 30], ⟨479, true, (24433/200000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (24433/200000)⟩, ⟨139, true, (133663/1000000)⟩, ⟨129, true, (51909/500000)⟩, ⟨138, true, (3053/25000)⟩, ⟨269, true, (80417/500000)⟩, ⟨126, true, (174803/1000000)⟩, ⟨29, true, (108859/1000000)⟩, ⟨569, true, (168221/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 8, [19, 87, 2, 89, 72], ⟨149, true, (10109/100000)⟩⟩, ⟨.polynomial 57, [49, 25, 92, 24, 21, 105, 74], ⟨47, true, (187833/1000000)⟩⟩, ⟨.polynomial 11, [99, 104, 11, 108, 96, 19, 82], ⟨346, true, (14521/100000)⟩⟩, ⟨.polynomial 72, [98, 105, 11, 109, 97, 52, 83], ⟨356, true, (33577/200000)⟩⟩, ⟨.polynomial 13, [98, 50, 36, 15, 7, 103, 82], ⟨168, true, (4833/40000)⟩⟩, ⟨.polynomial 16, [59, 8, 107, 100, 54, 99, 88], ⟨568, true, (176813/1000000)⟩⟩, ⟨.polynomial 19, [114, 94, 110, 103, 24, 97, 88], ⟨357, true, (180289/1000000)⟩⟩, ⟨.polynomial 58, [46, 6, 42, 27, 11, 95, 20], ⟨279, true, (16741/100000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (16741/100000)⟩, ⟨357, true, (180289/1000000)⟩, ⟨568, true, (176813/1000000)⟩, ⟨168, true, (4833/40000)⟩, ⟨356, true, (33577/200000)⟩, ⟨346, true, (14521/100000)⟩, ⟨47, true, (187833/1000000)⟩, ⟨149, true, (10109/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨279, true, (16741/100000)⟩, ⟨357, true, (180289/1000000)⟩, ⟨568, true, (176813/1000000)⟩, ⟨168, true, (4833/40000)⟩, ⟨356, true, (33577/200000)⟩, ⟨346, true, (14521/100000)⟩, ⟨47, true, (187833/1000000)⟩, ⟨149, true, (10109/100000)⟩, ⟨479, true, (24433/200000)⟩, ⟨139, true, (133663/1000000)⟩, ⟨129, true, (51909/500000)⟩, ⟨138, true, (3053/25000)⟩, ⟨126, true, (174803/1000000)⟩, ⟨29, true, (108859/1000000)⟩, ⟨569, true, (168221/500000)⟩, ⟨146, true, (192059/500000)⟩, ⟨259, true, (88137/200000)⟩, ⟨247, false, (280239/500000)⟩, ⟨237, true, (82013/250000)⟩, ⟨15, true, (382719/1000000)⟩, ⟨48, true, (322917/1000000)⟩, ⟨37, true, (3151/10000)⟩, ⟨249, true, (178669/250000)⟩, ⟨124, true, (739537/1000000)⟩, ⟨127, true, (223017/1000000)⟩, ⟨579, true, (130101/1000000)⟩, ⟨27, true, (33037/250000)⟩, ⟨17, true, (178587/1000000)⟩, ⟨457, true, (18703/200000)⟩, ⟨16, true, (45621/250000)⟩, ⟨679, true, (3231/31250)⟩, ⟨236, true, (65309/500000)⟩, ⟨467, true, (32573/200000)⟩, ⟨13, true, (382081/1000000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨49, true, (233409/500000)⟩, ⟨157, true, (27783/250000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 41, 43, 45, 46, 51, 56, 59, 60, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 59, [81, 14, 35, 69, 13, 37, 44], ⟨56, true, (90751/500000)⟩⟩, ⟨.polynomial 21, [82, 37, 24, 75, 81, 29, 53], ⟨257, true, (28813/200000)⟩⟩, ⟨.polynomial 60, [36, 58, 61, 26, 18, 60, 46], ⟨157, true, (111409/1000000)⟩⟩, ⟨.polynomial 24, [81, 59, 22, 65, 36, 28, 43], ⟨79, true, (158077/1000000)⟩⟩, ⟨.polynomial 26, [10, 31, 62], ⟨14, true, (22971/50000)⟩⟩, ⟨.polynomial 73, [11, 1, 13], ⟨49, true, (18723/40000)⟩⟩, ⟨.polynomial 61, [80, 33, 3], ⟨15, true, (95749/250000)⟩⟩, ⟨.polynomial 62, [6, 79, 9], ⟨58, true, (90263/200000)⟩⟩]
def state54 : List Endpoint := [⟨58, true, (90263/200000)⟩, ⟨15, true, (95749/250000)⟩, ⟨49, true, (18723/40000)⟩, ⟨14, true, (22971/50000)⟩, ⟨79, true, (158077/1000000)⟩, ⟨157, true, (111409/1000000)⟩, ⟨257, true, (28813/200000)⟩, ⟨56, true, (90751/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 29, [39, 20, 72], ⟨123, true, (398421/1000000)⟩⟩, ⟨.polynomial 67, [54, 79, 21], ⟨146, false, (152173/250000)⟩⟩, ⟨.polynomial 31, [79, 78, 12], ⟨258, true, (362813/1000000)⟩⟩, ⟨.polynomial 35, [43, 19, 41], ⟨469, true, (194211/500000)⟩⟩, ⟨.polynomial 64, [30, 29], ⟨234, true, (148319/1000000)⟩⟩, ⟨.polynomial 65, [6], ⟨13, true, (95749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 19, 89, 91, 88, 15, 42], ⟨567, true, (102957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 19, 14, 92, 35, 81, 75], ⟨468, true, (68519/500000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (68519/500000)⟩, ⟨567, true, (102957/1000000)⟩, ⟨13, true, (95749/250000)⟩, ⟨234, true, (148319/1000000)⟩, ⟨469, true, (194211/500000)⟩, ⟨258, true, (362813/1000000)⟩, ⟨146, false, (152173/250000)⟩, ⟨123, true, (398421/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 13, 43, 90, 97, 50, 39], ⟨247, true, (5827/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 14, 44, 91, 96, 86, 29], ⟨267, true, (52263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 15, 45, 92, 93, 55, 33], ⟨467, true, (32611/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 22, 91, 48, 101, 10, 90], ⟨236, true, (130721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [68, 24, 89, 0, 46, 41, 94], ⟨67, true, (129159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 85, 33, 1, 21, 83, 77], ⟨679, true, (20697/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [60, 85, 4, 2, 32, 31, 78], ⟨169, true, (101909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 60, 92, 93, 103, 18, 16], ⟨16, true, (91373/500000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (91373/500000)⟩, ⟨169, true, (101909/1000000)⟩, ⟨679, true, (20697/200000)⟩, ⟨67, true, (129159/1000000)⟩, ⟨236, true, (130721/1000000)⟩, ⟨467, true, (32611/200000)⟩, ⟨267, true, (52263/500000)⟩, ⟨247, true, (5827/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 39, 36, 94, 95, 90, 35], ⟨368, true, (96089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 83, 49, 8, 70], ⟨127, false, (410567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 84, 50, 9, 13, 93], ⟨347, true, (215149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [72, 85, 51, 10, 61, 88], ⟨457, true, (93537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [45, 9, 10, 98, 51, 52], ⟨126, true, (43731/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [46, 10, 11, 99, 51, 29], ⟨269, true, (161061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [74, 18, 0, 100, 74], ⟨469, false, (311217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 39, 93, 4, 95, 46, 8], ⟨167, true, (6417/50000)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (6417/50000)⟩, ⟨469, false, (311217/500000)⟩, ⟨269, true, (161061/1000000)⟩, ⟨126, true, (43731/250000)⟩, ⟨457, true, (93537/1000000)⟩, ⟨347, true, (215149/1000000)⟩, ⟨127, false, (410567/1000000)⟩, ⟨368, true, (96089/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨167, true, (6417/50000)⟩, ⟨469, false, (311217/500000)⟩, ⟨126, true, (43731/250000)⟩, ⟨457, true, (93537/1000000)⟩, ⟨127, false, (410567/1000000)⟩, ⟨368, true, (96089/1000000)⟩, ⟨16, true, (91373/500000)⟩, ⟨679, true, (20697/200000)⟩, ⟨67, true, (129159/1000000)⟩, ⟨236, true, (130721/1000000)⟩, ⟨467, true, (32611/200000)⟩, ⟨267, true, (52263/500000)⟩, ⟨247, true, (5827/15625)⟩, ⟨468, true, (68519/500000)⟩, ⟨567, true, (102957/1000000)⟩, ⟨13, true, (95749/250000)⟩, ⟨258, true, (362813/1000000)⟩, ⟨146, false, (152173/250000)⟩, ⟨58, true, (90263/200000)⟩, ⟨15, true, (95749/250000)⟩, ⟨49, true, (18723/40000)⟩, ⟨157, true, (111409/1000000)⟩, ⟨257, true, (28813/200000)⟩, ⟨56, true, (90751/500000)⟩, ⟨279, true, (16741/100000)⟩, ⟨357, true, (180289/1000000)⟩, ⟨149, true, (10109/100000)⟩, ⟨479, true, (24433/200000)⟩, ⟨129, true, (51909/500000)⟩, ⟨569, true, (168221/500000)⟩, ⟨124, true, (739537/1000000)⟩, ⟨579, true, (130101/1000000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 39, 40, 42, 46, 55, 57, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 31, 58, 25, 15, 19, 69], ⟨17, true, (89461/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [18, 1, 11, 55, 78, 77, 76], ⟨27, true, (132217/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 2, 12, 56, 57, 55, 31], ⟨579, true, (65097/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 10, 30, 13, 33, 5, 31], ⟨127, true, (223467/1000000)⟩⟩, ⟨.polynomial 37, [15, 4], ⟨124, true, (184929/250000)⟩⟩, ⟨.polynomial 38, [16, 12], ⟨249, true, (714861/1000000)⟩⟩, ⟨.polynomial 40, [79, 14, 65], ⟨37, true, (315159/1000000)⟩⟩, ⟨.polynomial 41, [78, 75, 20], ⟨48, true, (161519/500000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (161519/500000)⟩, ⟨37, true, (315159/1000000)⟩, ⟨249, true, (714861/1000000)⟩, ⟨124, true, (184929/250000)⟩, ⟨127, true, (223467/1000000)⟩, ⟨579, true, (65097/500000)⟩, ⟨27, true, (132217/1000000)⟩, ⟨17, true, (89461/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [78, 7, 29], ⟨15, true, (383331/1000000)⟩⟩, ⟨.polynomial 46, [18, 11, 69], ⟨123, true, (79729/200000)⟩⟩, ⟨.polynomial 47, [19, 21, 69], ⟨237, true, (328247/1000000)⟩⟩, ⟨.polynomial 68, [52, 77, 13], ⟨146, false, (608571/1000000)⟩⟩, ⟨.polynomial 48, [53, 8, 66], ⟨247, false, (140007/250000)⟩⟩, ⟨.polynomial 49, [35, 9, 34], ⟨125, true, (478941/1000000)⟩⟩, ⟨.polynomial 51, [36, 38, 11], ⟨259, true, (441669/1000000)⟩⟩, ⟨.polynomial 52, [69, 25, 15], ⟨146, true, (76879/200000)⟩⟩]
def state59 : List Endpoint := [⟨146, true, (76879/200000)⟩, ⟨259, true, (441669/1000000)⟩, ⟨125, true, (478941/1000000)⟩, ⟨247, false, (140007/250000)⟩, ⟨146, false, (608571/1000000)⟩, ⟨237, true, (328247/1000000)⟩, ⟨123, true, (79729/200000)⟩, ⟨15, true, (383331/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [37, 30, 16], ⟨156, true, (171353/500000)⟩⟩, ⟨.polynomial 53, [31, 14, 24], ⟨569, true, (84159/250000)⟩⟩, ⟨.polynomial 54, [95, 46, 94, 12, 59], ⟨29, true, (3403/31250)⟩⟩, ⟨.polynomial 55, [14, 30, 85, 15, 6], ⟨126, true, (175173/1000000)⟩⟩, ⟨.polynomial 70, [86, 44, 14, 31, 7], ⟨269, true, (6449/40000)⟩⟩, ⟨.polynomial 56, [11, 83, 88, 84, 66], ⟨138, true, (24443/200000)⟩⟩, ⟨.polynomial 6, [98, 48, 91, 17, 70], ⟨129, true, (51923/500000)⟩⟩, ⟨.polynomial 7, [38, 76, 92, 84, 70], ⟨139, true, (4181/31250)⟩⟩]
def state60 : List Endpoint := [⟨139, true, (4181/31250)⟩, ⟨129, true, (51923/500000)⟩, ⟨138, true, (24443/200000)⟩, ⟨269, true, (6449/40000)⟩, ⟨126, true, (175173/1000000)⟩, ⟨29, true, (3403/31250)⟩, ⟨569, true, (84159/250000)⟩, ⟨156, true, (171353/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [36, 76, 48, 78, 28], ⟨479, true, (24479/200000)⟩⟩, ⟨.polynomial 8, [19, 78, 2, 80, 63], ⟨149, true, (25279/250000)⟩⟩, ⟨.polynomial 57, [58, 25, 83, 24, 21, 96, 65], ⟨47, true, (188021/1000000)⟩⟩, ⟨.polynomial 11, [90, 95, 11, 99, 87, 19, 73], ⟨346, true, (145259/1000000)⟩⟩, ⟨.polynomial 72, [89, 96, 11, 100, 88, 46, 74], ⟨356, true, (5251/31250)⟩⟩, ⟨.polynomial 13, [89, 45, 34, 15, 7, 94, 73], ⟨168, true, (60511/500000)⟩⟩, ⟨.polynomial 16, [53, 8, 98, 91, 48, 90, 79], ⟨568, true, (44257/250000)⟩⟩, ⟨.polynomial 19, [105, 85, 101, 94, 24, 88, 79], ⟨357, true, (90149/500000)⟩⟩]
def state61 : List Endpoint := [⟨357, true, (90149/500000)⟩, ⟨568, true, (44257/250000)⟩, ⟨168, true, (60511/500000)⟩, ⟨356, true, (5251/31250)⟩, ⟨346, true, (145259/1000000)⟩, ⟨47, true, (188021/1000000)⟩, ⟨149, true, (25279/250000)⟩, ⟨479, true, (24479/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 58, [43, 6, 39, 27, 11, 86, 20], ⟨279, true, (16779/100000)⟩⟩, ⟨.polynomial 59, [110, 15, 53, 98, 14, 66, 73], ⟨56, true, (36341/200000)⟩⟩, ⟨.polynomial 21, [111, 55, 29, 104, 110, 37, 82], ⟨257, true, (144193/1000000)⟩⟩, ⟨.polynomial 60, [67, 87, 90, 31, 20, 89, 75], ⟨157, true, (55781/500000)⟩⟩, ⟨.polynomial 24, [110, 88, 27, 94, 51, 33, 72], ⟨79, true, (79159/500000)⟩⟩, ⟨.polynomial 26, [10, 36, 91], ⟨14, true, (459943/1000000)⟩⟩, ⟨.polynomial 73, [11, 1, 13], ⟨49, true, (234367/500000)⟩⟩, ⟨.polynomial 61, [109, 38, 3], ⟨15, true, (95871/250000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (95871/250000)⟩, ⟨49, true, (234367/500000)⟩, ⟨14, true, (459943/1000000)⟩, ⟨79, true, (79159/500000)⟩, ⟨157, true, (55781/500000)⟩, ⟨257, true, (144193/1000000)⟩, ⟨56, true, (36341/200000)⟩, ⟨279, true, (16779/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨15, true, (95871/250000)⟩, ⟨49, true, (234367/500000)⟩, ⟨14, true, (459943/1000000)⟩, ⟨157, true, (55781/500000)⟩, ⟨257, true, (144193/1000000)⟩, ⟨56, true, (36341/200000)⟩, ⟨279, true, (16779/100000)⟩, ⟨357, true, (90149/500000)⟩, ⟨568, true, (44257/250000)⟩, ⟨168, true, (60511/500000)⟩, ⟨356, true, (5251/31250)⟩, ⟨346, true, (145259/1000000)⟩, ⟨149, true, (25279/250000)⟩, ⟨479, true, (24479/200000)⟩, ⟨139, true, (4181/31250)⟩, ⟨129, true, (51923/500000)⟩, ⟨138, true, (24443/200000)⟩, ⟨126, true, (175173/1000000)⟩, ⟨569, true, (84159/250000)⟩, ⟨146, true, (76879/200000)⟩, ⟨247, false, (140007/250000)⟩, ⟨237, true, (328247/1000000)⟩, ⟨48, true, (161519/500000)⟩, ⟨37, true, (315159/1000000)⟩, ⟨249, true, (714861/1000000)⟩, ⟨124, true, (184929/250000)⟩, ⟨127, true, (223467/1000000)⟩, ⟨579, true, (65097/500000)⟩, ⟨27, true, (132217/1000000)⟩, ⟨17, true, (89461/500000)⟩, ⟨457, true, (93537/1000000)⟩, ⟨16, true, (91373/500000)⟩, ⟨679, true, (20697/200000)⟩, ⟨236, true, (130721/1000000)⟩, ⟨467, true, (32611/200000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51665148811/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 43, 46, 47, 49, 50, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [5, 70, 8], ⟨58, true, (451733/1000000)⟩⟩, ⟨.polynomial 29, [34, 18, 63], ⟨123, true, (199447/500000)⟩⟩, ⟨.polynomial 67, [45, 70, 19], ⟨146, false, (304161/500000)⟩⟩, ⟨.polynomial 31, [70, 69, 11], ⟨258, true, (90757/250000)⟩⟩, ⟨.polynomial 35, [38, 17, 36], ⟨469, true, (77787/200000)⟩⟩, ⟨.polynomial 64, [26, 25], ⟨234, true, (18569/125000)⟩⟩, ⟨.polynomial 65, [6], ⟨13, true, (95871/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 18, 80, 82, 79, 14, 37], ⟨567, true, (1287/12500)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (1287/12500)⟩, ⟨13, true, (95871/250000)⟩, ⟨234, true, (18569/125000)⟩, ⟨469, true, (77787/200000)⟩, ⟨258, true, (90757/250000)⟩, ⟨146, false, (304161/500000)⟩, ⟨123, true, (199447/500000)⟩, ⟨58, true, (451733/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 18, 13, 83, 30, 72, 66], ⟨468, true, (1371/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 12, 38, 81, 88, 44, 34], ⟨247, true, (23313/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 13, 39, 82, 87, 77, 27], ⟨267, true, (104579/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 14, 40, 83, 84, 47, 30], ⟨467, true, (163149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 21, 82, 43, 92, 10, 81], ⟨236, true, (6539/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 23, 80, 0, 41, 36, 85], ⟨67, true, (129189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 76, 31, 1, 20, 74, 68], ⟨679, true, (51769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [52, 76, 4, 2, 30, 29, 69], ⟨169, true, (5097/50000)⟩⟩]
def state64 : List Endpoint := [⟨169, true, (5097/50000)⟩, ⟨679, true, (51769/500000)⟩, ⟨67, true, (129189/1000000)⟩, ⟨236, true, (6539/50000)⟩, ⟨467, true, (163149/1000000)⟩, ⟨267, true, (104579/1000000)⟩, ⟨247, true, (23313/62500)⟩, ⟨468, true, (1371/10000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 52, 83, 84, 94, 18, 16], ⟨16, true, (45721/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 36, 34, 85, 86, 81, 33], ⟨368, true, (96099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 74, 44, 8, 61], ⟨127, false, (410487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [62, 75, 45, 9, 13, 84], ⟨347, true, (215217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [63, 76, 46, 10, 55, 79], ⟨457, true, (23387/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [41, 9, 10, 89, 46, 47], ⟨126, true, (175243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [42, 10, 11, 90, 46, 28], ⟨269, true, (40339/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [65, 18, 0, 91, 65], ⟨469, false, (622139/1000000)⟩⟩]
def state65 : List Endpoint := [⟨469, false, (622139/1000000)⟩, ⟨269, true, (40339/250000)⟩, ⟨126, true, (175243/1000000)⟩, ⟨457, true, (23387/250000)⟩, ⟨347, true, (215217/1000000)⟩, ⟨127, false, (410487/1000000)⟩, ⟨368, true, (96099/1000000)⟩, ⟨16, true, (45721/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 37, 84, 4, 86, 43, 8], ⟨167, true, (6419/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 52, 85, 32, 18, 25, 96], ⟨17, true, (89551/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 1, 14, 82, 105, 104, 103], ⟨27, true, (132253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 2, 15, 83, 84, 82, 45], ⟨579, true, (65123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 41, 16, 53, 6, 43], ⟨127, true, (44743/200000)⟩⟩, ⟨.polynomial 37, [18, 4], ⟨124, true, (739809/1000000)⟩⟩, ⟨.polynomial 38, [19, 15], ⟨249, true, (714967/1000000)⟩⟩, ⟨.polynomial 40, [106, 17, 92], ⟨37, true, (315189/1000000)⟩⟩]
def state66 : List Endpoint := [⟨37, true, (315189/1000000)⟩, ⟨249, true, (714967/1000000)⟩, ⟨124, true, (739809/1000000)⟩, ⟨127, true, (44743/200000)⟩, ⟨579, true, (65123/500000)⟩, ⟨27, true, (132253/1000000)⟩, ⟨17, true, (89551/500000)⟩, ⟨167, true, (6419/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨37, true, (315189/1000000)⟩, ⟨249, true, (714967/1000000)⟩, ⟨124, true, (739809/1000000)⟩, ⟨127, true, (44743/200000)⟩, ⟨579, true, (65123/500000)⟩, ⟨27, true, (132253/1000000)⟩, ⟨17, true, (89551/500000)⟩, ⟨167, true, (6419/50000)⟩, ⟨126, true, (175243/1000000)⟩, ⟨457, true, (23387/250000)⟩, ⟨127, false, (410487/1000000)⟩, ⟨368, true, (96099/1000000)⟩, ⟨16, true, (45721/250000)⟩, ⟨679, true, (51769/500000)⟩, ⟨236, true, (6539/50000)⟩, ⟨467, true, (163149/1000000)⟩, ⟨267, true, (104579/1000000)⟩, ⟨247, true, (23313/62500)⟩, ⟨468, true, (1371/10000)⟩, ⟨567, true, (1287/12500)⟩, ⟨13, true, (95871/250000)⟩, ⟨258, true, (90757/250000)⟩, ⟨58, true, (451733/1000000)⟩, ⟨49, true, (234367/500000)⟩, ⟨157, true, (55781/500000)⟩, ⟨257, true, (144193/1000000)⟩, ⟨56, true, (36341/200000)⟩, ⟨279, true, (16779/100000)⟩, ⟨149, true, (25279/250000)⟩, ⟨129, true, (51923/500000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35546659/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (572597560541/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 28, 31, 33, 35, 36, 37, 38, 44, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [67, 64, 18], ⟨48, true, (3231/10000)⟩⟩, ⟨.polynomial 46, [15, 9, 57], ⟨123, true, (399023/1000000)⟩⟩, ⟨.polynomial 47, [16, 18, 57], ⟨237, true, (328359/1000000)⟩⟩, ⟨.polynomial 68, [41, 65, 11], ⟨146, false, (152063/250000)⟩⟩, ⟨.polynomial 48, [42, 7, 54], ⟨247, false, (27989/50000)⟩⟩, ⟨.polynomial 49, [30, 8, 29], ⟨125, true, (47947/100000)⟩⟩, ⟨.polynomial 51, [31, 33, 10], ⟨259, true, (442229/1000000)⟩⟩, ⟨.polynomial 52, [57, 22, 14], ⟨146, true, (384529/1000000)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (384529/1000000)⟩, ⟨259, true, (442229/1000000)⟩, ⟨125, true, (47947/100000)⟩, ⟨247, false, (27989/50000)⟩, ⟨146, false, (152063/250000)⟩, ⟨237, true, (328359/1000000)⟩, ⟨123, true, (399023/1000000)⟩, ⟨48, true, (3231/10000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 69, [32, 27, 15], ⟨156, true, (171451/500000)⟩⟩, ⟨.polynomial 53, [28, 13, 22], ⟨569, true, (42093/125000)⟩⟩, ⟨.polynomial 54, [83, 39, 82, 11, 48], ⟨29, true, (27229/250000)⟩⟩, ⟨.polynomial 55, [13, 27, 73, 14, 6], ⟨126, true, (175379/1000000)⟩⟩, ⟨.polynomial 70, [74, 39, 13, 28, 7], ⟨269, true, (161447/1000000)⟩⟩, ⟨.polynomial 56, [11, 71, 76, 72, 55], ⟨138, true, (122269/1000000)⟩⟩, ⟨.polynomial 6, [86, 42, 79, 16, 59], ⟨129, true, (5193/50000)⟩⟩, ⟨.polynomial 7, [35, 64, 80, 72, 59], ⟨139, true, (6693/50000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (6693/50000)⟩, ⟨129, true, (5193/50000)⟩, ⟨138, true, (122269/1000000)⟩, ⟨269, true, (161447/1000000)⟩, ⟨126, true, (175379/1000000)⟩, ⟨29, true, (27229/250000)⟩, ⟨569, true, (42093/125000)⟩, ⟨156, true, (171451/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 71, [33, 64, 43, 66, 26], ⟨479, true, (122523/1000000)⟩⟩, ⟨.polynomial 8, [18, 66, 2, 68, 52], ⟨149, true, (101131/1000000)⟩⟩, ⟨.polynomial 57, [48, 24, 71, 23, 20, 84, 54], ⟨47, true, (94061/500000)⟩⟩, ⟨.polynomial 72, [76, 83, 10, 87, 75, 41, 62], ⟨356, true, (42027/250000)⟩⟩, ⟨.polynomial 13, [76, 41, 31, 14, 6, 81, 61], ⟨168, true, (121129/1000000)⟩⟩, ⟨.polynomial 16, [47, 7, 85, 78, 43, 77, 67], ⟨568, true, (8857/50000)⟩⟩, ⟨.polynomial 19, [92, 72, 88, 81, 22, 75, 67], ⟨357, true, (180303/1000000)⟩⟩, ⟨.polynomial 58, [39, 5, 36, 25, 10, 73, 19], ⟨279, true, (42001/250000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (42001/250000)⟩, ⟨357, true, (180303/1000000)⟩, ⟨568, true, (8857/50000)⟩, ⟨168, true, (121129/1000000)⟩, ⟨356, true, (42027/250000)⟩, ⟨47, true, (94061/500000)⟩, ⟨149, true, (101131/1000000)⟩, ⟨479, true, (122523/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [97, 14, 47, 85, 13, 55, 61], ⟨56, true, (90907/500000)⟩⟩, ⟨.polynomial 21, [98, 49, 27, 91, 97, 34, 70], ⟨257, true, (72131/500000)⟩⟩, ⟨.polynomial 60, [56, 74, 77, 29, 19, 76, 63], ⟨157, true, (111647/1000000)⟩⟩, ⟨.polynomial 26, [8, 33, 77], ⟨14, true, (7191/15625)⟩⟩, ⟨.polynomial 61, [94, 34, 1], ⟨15, true, (383749/1000000)⟩⟩, ⟨.polynomial 29, [43, 17, 85], ⟨123, true, (399159/1000000)⟩⟩, ⟨.polynomial 67, [68, 92, 18], ⟨146, false, (152029/250000)⟩⟩, ⟨.polynomial 31, [92, 91, 9], ⟨258, true, (18157/50000)⟩⟩]
def state70 : List Endpoint := [⟨258, true, (18157/50000)⟩, ⟨146, false, (152029/250000)⟩, ⟨123, true, (399159/1000000)⟩, ⟨15, true, (383749/1000000)⟩, ⟨14, true, (7191/15625)⟩, ⟨157, true, (111647/1000000)⟩, ⟨257, true, (72131/500000)⟩, ⟨56, true, (90907/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨258, true, (18157/50000)⟩, ⟨146, false, (152029/250000)⟩, ⟨123, true, (399159/1000000)⟩, ⟨15, true, (383749/1000000)⟩, ⟨14, true, (7191/15625)⟩, ⟨157, true, (111647/1000000)⟩, ⟨257, true, (72131/500000)⟩, ⟨56, true, (90907/500000)⟩, ⟨279, true, (42001/250000)⟩, ⟨357, true, (180303/1000000)⟩, ⟨168, true, (121129/1000000)⟩, ⟨356, true, (42027/250000)⟩, ⟨149, true, (101131/1000000)⟩, ⟨479, true, (122523/1000000)⟩, ⟨139, true, (6693/50000)⟩, ⟨129, true, (5193/50000)⟩, ⟨138, true, (122269/1000000)⟩, ⟨126, true, (175379/1000000)⟩, ⟨569, true, (42093/125000)⟩, ⟨146, true, (384529/1000000)⟩, ⟨247, false, (27989/50000)⟩, ⟨237, true, (328359/1000000)⟩, ⟨48, true, (3231/10000)⟩, ⟨249, true, (714967/1000000)⟩, ⟨124, true, (739809/1000000)⟩, ⟨127, true, (44743/200000)⟩, ⟨579, true, (65123/500000)⟩, ⟨17, true, (89551/500000)⟩, ⟨16, true, (45721/250000)⟩, ⟨679, true, (51769/500000)⟩, ⟨467, true, (163149/1000000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨456, true, (200299/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (6460237663/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170733122641903/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 27, 29, 31, 33, 34, 35, 36, 38, 44, 45, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 35, [30, 13, 29], ⟨469, true, (38921/100000)⟩⟩, ⟨.polynomial 64, [22, 21], ⟨234, true, (74341/500000)⟩⟩, ⟨.polynomial 65, [5], ⟨13, true, (383749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 14, 10, 69, 25, 60, 55], ⟨468, true, (34283/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 9, 31, 68, 73, 35, 28], ⟨247, true, (373051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 10, 32, 69, 72, 64, 22], ⟨267, true, (3269/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 11, 33, 70, 71, 38, 25], ⟨467, true, (163197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 17, 69, 35, 77, 9, 68], ⟨236, true, (130813/1000000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (130813/1000000)⟩, ⟨467, true, (163197/1000000)⟩, ⟨267, true, (3269/31250)⟩, ⟨247, true, (373051/1000000)⟩, ⟨468, true, (34283/250000)⟩, ⟨13, true, (383749/1000000)⟩, ⟨234, true, (74341/500000)⟩, ⟨469, true, (38921/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 64, 25, 0, 16, 62, 56], ⟨679, true, (6473/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [42, 64, 3, 1, 24, 23, 57], ⟨169, true, (25489/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 42, 69, 70, 78, 14, 13], ⟨16, true, (182959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 30, 28, 71, 72, 68, 27], ⟨368, true, (19221/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 62, 37, 7, 10, 70], ⟨347, true, (107627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [33, 6, 7, 73, 37, 38], ⟨126, true, (175417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [34, 7, 8, 74, 37, 22], ⟨269, true, (161519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [53, 14, 0, 75, 53], ⟨469, false, (77747/125000)⟩⟩]
def state72 : List Endpoint := [⟨469, false, (77747/125000)⟩, ⟨269, true, (161519/1000000)⟩, ⟨126, true, (175417/1000000)⟩, ⟨347, true, (107627/500000)⟩, ⟨368, true, (19221/200000)⟩, ⟨16, true, (182959/1000000)⟩, ⟨169, true, (25489/250000)⟩, ⟨679, true, (6473/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [54, 29, 24, 11, 47, 67], ⟨457, true, (46791/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 30, 71, 4, 73, 36, 7], ⟨167, true, (321/2500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 44, 72, 27, 15, 21, 81], ⟨17, true, (179201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 1, 12, 69, 88, 87, 86], ⟨27, true, (8267/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 2, 13, 70, 71, 69, 38], ⟨579, true, (32569/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 12, 34, 14, 45, 7, 36], ⟨127, true, (4477/20000)⟩⟩, ⟨.polynomial 37, [16, 4], ⟨124, true, (369929/500000)⟩⟩, ⟨.polynomial 38, [17, 14], ⟨249, true, (357513/500000)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (357513/500000)⟩, ⟨124, true, (369929/500000)⟩, ⟨127, true, (4477/20000)⟩, ⟨579, true, (32569/250000)⟩, ⟨27, true, (8267/62500)⟩, ⟨17, true, (179201/1000000)⟩, ⟨167, true, (321/2500)⟩, ⟨457, true, (46791/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨249, true, (357513/500000)⟩, ⟨124, true, (369929/500000)⟩, ⟨127, true, (4477/20000)⟩, ⟨579, true, (32569/250000)⟩, ⟨27, true, (8267/62500)⟩, ⟨17, true, (179201/1000000)⟩, ⟨457, true, (46791/500000)⟩, ⟨126, true, (175417/1000000)⟩, ⟨368, true, (19221/200000)⟩, ⟨16, true, (182959/1000000)⟩, ⟨679, true, (6473/62500)⟩, ⟨236, true, (130813/1000000)⟩, ⟨267, true, (3269/31250)⟩, ⟨468, true, (34283/250000)⟩, ⟨258, true, (18157/50000)⟩, ⟨157, true, (111647/1000000)⟩, ⟨257, true, (72131/500000)⟩, ⟨279, true, (42001/250000)⟩, ⟨149, true, (101131/1000000)⟩, ⟨245, true, (386299/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (6460237663/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (117638657/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 10, 12, 13, 15, 16, 18, 20, 24, 29, 30, 32, 36, 55, 60, 61, 63, 65, 66, 67, 68, 70, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 41, [43, 40, 13], ⟨48, true, (80783/250000)⟩⟩, ⟨.polynomial 46, [12, 8, 35], ⟨123, true, (39923/100000)⟩⟩, ⟨.polynomial 68, [24, 40, 9], ⟨146, false, (304039/500000)⟩⟩, ⟨.polynomial 48, [25, 5, 33], ⟨247, false, (111929/200000)⟩⟩, ⟨.polynomial 49, [20, 6, 19], ⟨125, true, (479759/1000000)⟩⟩, ⟨.polynomial 55, [6, 17, 43, 7, 1], ⟨126, true, (175491/1000000)⟩⟩, ⟨.polynomial 70, [44, 23, 6, 18, 2], ⟨269, true, (161569/1000000)⟩⟩, ⟨.polynomial 56, [5, 42, 46, 43, 32], ⟨138, true, (61149/500000)⟩⟩]
def state74 : List Endpoint := [⟨138, true, (61149/500000)⟩, ⟨269, true, (161569/1000000)⟩, ⟨126, true, (175491/1000000)⟩, ⟨125, true, (479759/1000000)⟩, ⟨247, false, (111929/200000)⟩, ⟨146, false, (304039/500000)⟩, ⟨123, true, (39923/100000)⟩, ⟨48, true, (80783/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 6, [52, 26, 49, 9, 35], ⟨129, true, (25967/250000)⟩⟩, ⟨.polynomial 8, [9, 38, 0, 40, 29], ⟨149, true, (101139/1000000)⟩⟩, ⟨.polynomial 57, [29, 15, 42, 14, 11, 52, 31], ⟨47, true, (188177/1000000)⟩⟩, ⟨.polynomial 13, [45, 25, 19, 6, 3, 48, 35], ⟨168, true, (121187/1000000)⟩⟩, ⟨.polynomial 58, [24, 2, 22, 13, 5, 42, 9], ⟨279, true, (84061/500000)⟩⟩, ⟨.polynomial 21, [58, 28, 14, 55, 57, 19, 40], ⟨257, true, (9019/62500)⟩⟩, ⟨.polynomial 26, [3, 19, 44], ⟨14, true, (230189/500000)⟩⟩, ⟨.polynomial 29, [26, 9, 49], ⟨123, true, (49913/125000)⟩⟩]
def state75 : List Endpoint := [⟨123, true, (49913/125000)⟩, ⟨14, true, (230189/500000)⟩, ⟨257, true, (9019/62500)⟩, ⟨279, true, (84061/500000)⟩, ⟨168, true, (121187/1000000)⟩, ⟨47, true, (188177/1000000)⟩, ⟨149, true, (101139/1000000)⟩, ⟨129, true, (25967/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨123, true, (49913/125000)⟩, ⟨14, true, (230189/500000)⟩, ⟨257, true, (9019/62500)⟩, ⟨279, true, (84061/500000)⟩, ⟨168, true, (121187/1000000)⟩, ⟨126, true, (175491/1000000)⟩, ⟨48, true, (80783/250000)⟩, ⟨124, true, (369929/500000)⟩, ⟨579, true, (32569/250000)⟩, ⟨16, true, (182959/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 10, 15, 17, 19, 25, 39, 42, 44, 45, 49, 50, 51, 53, 55, 56, 58, 62] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 32, [2, 3, 8], ⟨259, true, (221351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [12, 5, 20, 10, 22, 1, 19], ⟨236, true, (13083/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [12, 17, 7, 0, 5, 16, 14], ⟨679, true, (20717/200000)⟩⟩]
def state76 : List Endpoint := [⟨679, true, (20717/200000)⟩, ⟨236, true, (13083/100000)⟩, ⟨259, true, (221351/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-80783/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-230189/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-49913/125000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-369929/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-221351/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-20717/200000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (80783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((80783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (230189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((230189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (49913/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((49913/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (369929/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((369929/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (221351/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((221351/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (20717/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((20717/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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

def terminalBox : Box := [((31/251),(416117/1000000)), ((31/251),(16837/40000)), ((23163/40000),(220/251)), ((446637/1000000),(220/251)), ((566207/1000000),(220/251)), ((320269/500000),(220/251)), ((9761/31250),(110777/200000)), ((43301/200000),(229019/500000)), ((306337/1000000),(110777/200000)), ((535947/1000000),(156699/200000)), ((744491/1000000),1), ((31/251),(553363/1000000)), ((31/251),(433793/1000000)), ((398647/500000),1)]

def box0 : Box := [((31/251),(416117/1000000)), ((31/251),(16837/40000)), ((23163/40000),(220/251)), ((446637/1000000),(220/251)), ((566207/1000000),(220/251)), ((320269/500000),(220/251)), ((156027/500000),(110777/200000)), ((43301/200000),(14323/31250)), ((76547/250000),(110777/200000)), ((267899/500000),(156699/200000)), ((743753/1000000),1), ((31/251),(553363/1000000)), ((31/251),(433793/1000000)), ((19887/25000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(446637/1000000)⟩, ⟨0,11,false,(553363/1000000)⟩, ⟨1,0,false,(416117/1000000)⟩, ⟨2,1,false,(16837/40000)⟩, ⟨2,2,true,(23163/40000)⟩, ⟨3,5,true,(320269/500000)⟩, ⟨4,4,true,(566207/1000000)⟩, ⟨4,12,false,(433793/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,10,true,(744491/1000000)⟩, ⟨6,13,true,(398647/500000)⟩, ⟨7,8,true,(306337/1000000)⟩, ⟨8,9,true,(535947/1000000)⟩, ⟨9,6,true,(9761/31250)⟩, ⟨10,7,false,(229019/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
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
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  exact coordinate_bounds p hbox hs hstate76


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpmp
