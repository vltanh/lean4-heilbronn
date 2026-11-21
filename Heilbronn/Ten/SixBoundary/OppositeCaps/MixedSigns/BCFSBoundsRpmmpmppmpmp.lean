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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-715546948337/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-812063149763/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4441182521727/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((5502396494381/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-135859/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1513258500237/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((27942157057191/3150050000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3545337031073/10040000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10441985549/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10441985549/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26209061981/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26209061981/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52147493001/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52147493001/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (83259408399041/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((83259408399041/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 66, 59], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [74, 48, 72, 50, 5], ⟨24, true, (209631/1000000)⟩⟩, ⟨.polynomial 2, [72, 41, 69, 44, 20], ⟨346, true, (24879/200000)⟩⟩, ⟨.polynomial 3, [71, 44, 68, 45, 23], ⟨138, true, (104941/500000)⟩⟩, ⟨.polynomial 4, [73, 43, 71, 44, 22], ⟨356, true, (173049/1000000)⟩⟩, ⟨.polynomial 5, [74, 51, 64, 60, 26], ⟨357, true, (136397/1000000)⟩⟩, ⟨.polynomial 6, [74, 31, 64, 46, 20], ⟨139, true, (114571/1000000)⟩⟩, ⟨.polynomial 7, [73, 53, 66, 60, 6], ⟨27, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨27, true, (102863/1000000)⟩, ⟨139, true, (114571/1000000)⟩, ⟨357, true, (136397/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨138, true, (104941/500000)⟩, ⟨346, true, (24879/200000)⟩, ⟨24, true, (209631/1000000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 74, 43, 83, 54, 78, 27], ⟨247, true, (12851/125000)⟩⟩, ⟨.polynomial 9, [58, 76, 41, 84, 57, 77, 29], ⟨126, true, (61103/500000)⟩⟩, ⟨.polynomial 10, [78, 58, 49, 8, 77, 59, 23], ⟨16, true, (14349/100000)⟩⟩, ⟨.polynomial 11, [33, 67, 48, 60, 4, 2, 19], ⟨137, true, (49621/500000)⟩⟩, ⟨.polynomial 12, [55, 84, 75, 66, 81, 60, 32], ⟨256, true, (123199/1000000)⟩⟩, ⟨.polynomial 13, [83, 59, 56, 5, 76, 66, 32], ⟨247, true, (140771/1000000)⟩⟩, ⟨.polynomial 14, [12, 9, 62, 83, 86, 57, 26], ⟨46, true, (29829/200000)⟩⟩, ⟨.polynomial 15, [63, 11, 59, 57, 62, 54, 26], ⟨468, true, (5741/40000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (5741/40000)⟩, ⟨46, true, (29829/200000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨256, true, (123199/1000000)⟩, ⟨137, true, (49621/500000)⟩, ⟨16, true, (14349/100000)⟩, ⟨126, true, (61103/500000)⟩, ⟨247, true, (12851/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 53, 62, 80, 75, 67, 16], ⟨27, true, (6461/62500)⟩⟩, ⟨.polynomial 17, [70, 47, 54, 66, 68, 48, 20], ⟨279, true, (57703/500000)⟩⟩, ⟨.polynomial 18, [1, 77, 64], ⟨25, true, (9043/31250)⟩⟩, ⟨.polynomial 19, [86, 4, 16], ⟨34, true, (18327/50000)⟩⟩, ⟨.polynomial 20, [39, 87, 15], ⟨56, false, (305223/500000)⟩⟩, ⟨.polynomial 21, [88, 10, 60], ⟨13, true, (32949/100000)⟩⟩, ⟨.polynomial 22, [76, 70, 19], ⟨234, true, (62079/200000)⟩⟩, ⟨.polynomial 23, [77, 10, 18], ⟨235, true, (6082/15625)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (6082/15625)⟩, ⟨234, true, (62079/200000)⟩, ⟨13, true, (32949/100000)⟩, ⟨56, false, (305223/500000)⟩, ⟨34, true, (18327/50000)⟩, ⟨25, true, (9043/31250)⟩, ⟨279, true, (57703/500000)⟩, ⟨27, true, (6461/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 14, 63], ⟨123, true, (154103/500000)⟩⟩, ⟨.polynomial 25, [73, 69, 9], ⟨248, true, (13181/40000)⟩⟩, ⟨.polynomial 26, [72, 8, 49], ⟨259, true, (150703/500000)⟩⟩, ⟨.polynomial 27, [21, 64, 50], ⟨359, true, (322397/1000000)⟩⟩, ⟨.polynomial 28, [52, 7], ⟨59, true, (56257/500000)⟩⟩, ⟨.polynomial 29, [4, 39], ⟨127, true, (4077/31250)⟩⟩, ⟨.polynomial 30, [7], ⟨123, true, (62079/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 77, 90, 14, 100, 7], ⟨357, true, (37963/250000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (37963/250000)⟩, ⟨123, true, (62079/200000)⟩, ⟨127, true, (4077/31250)⟩, ⟨59, true, (56257/500000)⟩, ⟨359, true, (322397/1000000)⟩, ⟨259, true, (150703/500000)⟩, ⟨248, true, (13181/40000)⟩, ⟨123, true, (154103/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 27, 92, 99, 90, 25, 57], ⟨169, true, (49933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 1, 92, 99, 91, 26, 58], ⟨179, true, (11911/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 73, 23, 101, 14, 76], ⟨346, true, (63143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 74, 24, 102, 98, 78, 71], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [54, 75, 25, 103, 50, 37], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [53, 72, 96, 98, 109, 85, 24], ⟨267, true, (48623/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 3, 86, 92, 19, 107, 101], ⟨56, true, (339463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 4, 87, 93, 112, 17, 101], ⟨16, true, (152533/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (152533/1000000)⟩, ⟨56, true, (339463/1000000)⟩, ⟨267, true, (48623/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (63143/500000)⟩, ⟨179, true, (11911/125000)⟩, ⟨169, true, (49933/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (152533/1000000)⟩, ⟨56, true, (339463/1000000)⟩, ⟨267, true, (48623/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (63143/500000)⟩, ⟨179, true, (11911/125000)⟩, ⟨169, true, (49933/500000)⟩, ⟨357, true, (37963/250000)⟩, ⟨123, true, (62079/200000)⟩, ⟨127, true, (4077/31250)⟩, ⟨59, true, (56257/500000)⟩, ⟨359, true, (322397/1000000)⟩, ⟨259, true, (150703/500000)⟩, ⟨248, true, (13181/40000)⟩, ⟨235, true, (6082/15625)⟩, ⟨234, true, (62079/200000)⟩, ⟨13, true, (32949/100000)⟩, ⟨25, true, (9043/31250)⟩, ⟨279, true, (57703/500000)⟩, ⟨27, true, (6461/62500)⟩, ⟨46, true, (29829/200000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨256, true, (123199/1000000)⟩, ⟨137, true, (49621/500000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 65, 66, 67, 68, 69, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 94, 97, 98, 99, 101, 102, 103, 105, 106, 107, 111, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 5, 65, 69, 20, 77, 73], ⟨67, true, (60597/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 6, 66, 70, 65, 9, 55], ⟨567, true, (25323/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [39, 27, 25, 71, 16, 61, 55], ⟨468, true, (147357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 54, 13, 25, 16, 55, 49], ⟨579, true, (14389/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 51, 14, 68, 20, 65, 64], ⟨347, true, (1903/10000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [36, 1, 24, 69, 70, 9, 55], ⟨467, true, (24801/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [35, 57, 30, 1, 18, 58, 52], ⟨579, true, (5867/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 56, 62, 2, 24, 81, 78], ⟨17, true, (35201/250000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (35201/250000)⟩, ⟨579, true, (5867/50000)⟩, ⟨467, true, (24801/200000)⟩, ⟨347, true, (1903/10000)⟩, ⟨579, true, (14389/125000)⟩, ⟨468, true, (147357/1000000)⟩, ⟨567, true, (25323/250000)⟩, ⟨67, true, (60597/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 57, 63, 3, 17, 74, 71], ⟨127, true, (83503/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [35, 2, 64, 17, 66, 57, 16], ⟨167, true, (117357/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [13, 0, 8, 57, 28, 91, 90], ⟨27, true, (62449/500000)⟩⟩, ⟨.polynomial 31, [67, 9], ⟨35, true, (350571/500000)⟩⟩, ⟨.polynomial 32, [1, 84, 76], ⟨25, true, (155449/500000)⟩⟩, ⟨.polynomial 33, [91, 34, 18], ⟨34, true, (368431/1000000)⟩⟩, ⟨.polynomial 34, [92, 14, 71], ⟨13, true, (338533/1000000)⟩⟩, ⟨.polynomial 35, [93, 14, 71], ⟨37, true, (153597/500000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (153597/500000)⟩, ⟨13, true, (338533/1000000)⟩, ⟨34, true, (368431/1000000)⟩, ⟨25, true, (155449/500000)⟩, ⟨35, true, (350571/500000)⟩, ⟨27, true, (62449/500000)⟩, ⟨167, true, (117357/1000000)⟩, ⟨127, true, (83503/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [89, 8, 67], ⟨14, true, (81701/250000)⟩⟩, ⟨.polynomial 37, [86, 82, 22], ⟨234, true, (156143/500000)⟩⟩, ⟨.polynomial 38, [87, 20, 74], ⟨237, true, (141623/500000)⟩⟩, ⟨.polynomial 39, [84, 81, 16], ⟨248, true, (333357/1000000)⟩⟩, ⟨.polynomial 40, [71, 14, 10], ⟨146, true, (167181/500000)⟩⟩, ⟨.polynomial 41, [9, 92, 6, 32, 62], ⟨15, true, (2483/20000)⟩⟩, ⟨.polynomial 1, [103, 2, 101, 88, 52], ⟨24, true, (215731/1000000)⟩⟩, ⟨.polynomial 3, [8, 82, 99, 83, 67], ⟨138, true, (216571/1000000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (216571/1000000)⟩, ⟨24, true, (215731/1000000)⟩, ⟨15, true, (2483/20000)⟩, ⟨146, true, (167181/500000)⟩, ⟨248, true, (333357/1000000)⟩, ⟨237, true, (141623/500000)⟩, ⟨234, true, (156143/500000)⟩, ⟨14, true, (81701/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨138, true, (216571/1000000)⟩, ⟨24, true, (215731/1000000)⟩, ⟨15, true, (2483/20000)⟩, ⟨146, true, (167181/500000)⟩, ⟨248, true, (333357/1000000)⟩, ⟨237, true, (141623/500000)⟩, ⟨234, true, (156143/500000)⟩, ⟨14, true, (81701/250000)⟩, ⟨37, true, (153597/500000)⟩, ⟨13, true, (338533/1000000)⟩, ⟨34, true, (368431/1000000)⟩, ⟨25, true, (155449/500000)⟩, ⟨35, true, (350571/500000)⟩, ⟨27, true, (62449/500000)⟩, ⟨127, true, (83503/500000)⟩, ⟨17, true, (35201/250000)⟩, ⟨579, true, (5867/50000)⟩, ⟨56, true, (339463/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨179, true, (11911/125000)⟩, ⟨235, true, (6082/15625)⟩, ⟨247, true, (140771/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 25, 27, 28, 30, 39, 46, 51, 52, 53, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 104, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [12, 48, 67, 49, 35], ⟨356, true, (34811/200000)⟩⟩, ⟨.polynomial 5, [13, 56, 64, 22, 39], ⟨357, true, (152853/1000000)⟩⟩, ⟨.polynomial 6, [11, 41, 64, 51, 34], ⟨139, true, (1537/12500)⟩⟩, ⟨.polynomial 9, [60, 70, 6, 73, 59, 12, 40], ⟨126, true, (27023/200000)⟩⟩, ⟨.polynomial 42, [62, 65, 48, 72, 8, 21, 31], ⟨46, true, (6681/40000)⟩⟩, ⟨.polynomial 10, [14, 61, 53, 6, 72, 62, 36], ⟨16, true, (76369/500000)⟩⟩, ⟨.polynomial 11, [26, 12, 52, 63, 3, 28, 35], ⟨137, true, (54949/500000)⟩⟩, ⟨.polynomial 12, [59, 75, 72, 67, 19, 63, 44], ⟨256, true, (124001/1000000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (124001/1000000)⟩, ⟨137, true, (54949/500000)⟩, ⟨16, true, (76369/500000)⟩, ⟨46, true, (6681/40000)⟩, ⟨126, true, (27023/200000)⟩, ⟨139, true, (1537/12500)⟩, ⟨357, true, (152853/1000000)⟩, ⟨356, true, (34811/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [18, 63, 60, 21, 73, 13, 44], ⟨247, true, (36713/250000)⟩⟩, ⟨.polynomial 43, [60, 62, 12, 68, 57, 13, 35], ⟨346, true, (134373/1000000)⟩⟩, ⟨.polynomial 15, [66, 10, 63, 61, 14, 58, 40], ⟨468, true, (152127/1000000)⟩⟩, ⟨.polynomial 44, [23, 31, 13, 57, 20, 27, 34], ⟨79, true, (67359/500000)⟩⟩, ⟨.polynomial 19, [79, 7, 2], ⟨34, true, (197199/500000)⟩⟩, ⟨.polynomial 21, [80, 7, 61], ⟨13, true, (169369/500000)⟩⟩, ⟨.polynomial 22, [74, 70, 4], ⟨234, true, (320373/1000000)⟩⟩, ⟨.polynomial 23, [75, 7, 14], ⟨235, true, (24441/62500)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (24441/62500)⟩, ⟨234, true, (320373/1000000)⟩, ⟨13, true, (169369/500000)⟩, ⟨34, true, (197199/500000)⟩, ⟨79, true, (67359/500000)⟩, ⟨468, true, (152127/1000000)⟩, ⟨346, true, (134373/1000000)⟩, ⟨247, true, (36713/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [76, 12, 64], ⟨123, true, (64223/200000)⟩⟩, ⟨.polynomial 25, [73, 70, 6], ⟨248, true, (338127/1000000)⟩⟩, ⟨.polynomial 27, [16, 64, 34], ⟨359, true, (363193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [57, 74, 82, 32, 31, 3], ⟨357, true, (76553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 19, 37, 87, 82, 17, 59], ⟨169, true, (104603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 1, 84, 29, 83, 18, 60], ⟨179, true, (48089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 70, 16, 89, 10, 68, 0], ⟨679, true, (49663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 65, 38, 87, 91, 79, 19], ⟨267, true, (98201/1000000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (98201/1000000)⟩, ⟨679, true, (49663/500000)⟩, ⟨179, true, (48089/500000)⟩, ⟨169, true, (104603/1000000)⟩, ⟨357, true, (76553/500000)⟩, ⟨359, true, (363193/1000000)⟩, ⟨248, true, (338127/1000000)⟩, ⟨123, true, (64223/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 14, 80, 84, 35, 36, 89], ⟨56, true, (172489/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 15, 81, 85, 94, 11, 32], ⟨16, true, (40143/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 16, 82, 86, 39, 34, 90], ⟨67, true, (32419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 17, 83, 87, 82, 7, 72], ⟨567, true, (101469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 68, 42, 83, 13, 80, 79], ⟨347, true, (2991/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 69, 43, 84, 85, 48, 32], ⟨467, true, (26157/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 72, 23, 1, 11, 73, 69], ⟨579, true, (30417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 72, 77, 2, 17, 38, 93], ⟨17, true, (147259/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (147259/1000000)⟩, ⟨579, true, (30417/250000)⟩, ⟨467, true, (26157/200000)⟩, ⟨347, true, (2991/15625)⟩, ⟨567, true, (101469/1000000)⟩, ⟨67, true, (32419/250000)⟩, ⟨16, true, (40143/250000)⟩, ⟨56, true, (172489/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨17, true, (147259/1000000)⟩, ⟨579, true, (30417/250000)⟩, ⟨467, true, (26157/200000)⟩, ⟨347, true, (2991/15625)⟩, ⟨567, true, (101469/1000000)⟩, ⟨67, true, (32419/250000)⟩, ⟨16, true, (40143/250000)⟩, ⟨56, true, (172489/500000)⟩, ⟨267, true, (98201/1000000)⟩, ⟨679, true, (49663/500000)⟩, ⟨179, true, (48089/500000)⟩, ⟨169, true, (104603/1000000)⟩, ⟨248, true, (338127/1000000)⟩, ⟨123, true, (64223/200000)⟩, ⟨235, true, (24441/62500)⟩, ⟨234, true, (320373/1000000)⟩, ⟨34, true, (197199/500000)⟩, ⟨247, true, (36713/250000)⟩, ⟨146, true, (167181/500000)⟩, ⟨25, true, (155449/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 23, 35, 43, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [23, 40, 45, 3, 13, 56, 53], ⟨127, true, (168219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [24, 41, 46, 4, 48, 19, 12], ⟨167, true, (30753/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [22, 0, 6, 41, 21, 70, 69], ⟨27, true, (1301/10000)⟩⟩, ⟨.polynomial 31, [49, 7], ⟨35, true, (701319/1000000)⟩⟩, ⟨.polynomial 32, [1, 66, 58], ⟨25, true, (3161/10000)⟩⟩, ⟨.polynomial 34, [71, 11, 52], ⟨13, true, (86643/250000)⟩⟩, ⟨.polynomial 35, [72, 11, 52], ⟨37, true, (78919/250000)⟩⟩, ⟨.polynomial 36, [70, 7, 48], ⟨14, true, (333259/1000000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (333259/1000000)⟩, ⟨37, true, (78919/250000)⟩, ⟨13, true, (86643/250000)⟩, ⟨25, true, (3161/10000)⟩, ⟨35, true, (701319/1000000)⟩, ⟨27, true, (1301/10000)⟩, ⟨167, true, (30753/250000)⟩, ⟨127, true, (168219/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [67, 16, 54], ⟨237, true, (284201/1000000)⟩⟩, ⟨.polynomial 40, [50, 11, 7], ⟨146, true, (346797/1000000)⟩⟩, ⟨.polynomial 45, [14, 11, 19], ⟨569, true, (322463/1000000)⟩⟩, ⟨.polynomial 46, [7, 60, 76, 62, 47], ⟨358, true, (120427/1000000)⟩⟩, ⟨.polynomial 4, [8, 59, 78, 60, 46], ⟨356, true, (544/3125)⟩⟩, ⟨.polynomial 47, [7, 1, 78, 61, 48], ⟨138, true, (10881/50000)⟩⟩, ⟨.polynomial 5, [10, 68, 76, 28, 51], ⟨357, true, (153131/1000000)⟩⟩, ⟨.polynomial 6, [9, 53, 76, 63, 46], ⟨139, true, (124093/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (124093/1000000)⟩, ⟨357, true, (153131/1000000)⟩, ⟨138, true, (10881/50000)⟩, ⟨356, true, (544/3125)⟩, ⟨358, true, (120427/1000000)⟩, ⟨569, true, (322463/1000000)⟩, ⟨146, true, (346797/1000000)⟩, ⟨237, true, (284201/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [72, 82, 6, 85, 71, 10, 52], ⟨126, true, (17177/125000)⟩⟩, ⟨.polynomial 42, [74, 77, 60, 84, 29, 24, 43], ⟨46, true, (85621/500000)⟩⟩, ⟨.polynomial 11, [28, 33, 63, 74, 2, 35, 46], ⟨137, true, (56073/500000)⟩⟩, ⟨.polynomial 12, [70, 86, 83, 78, 15, 74, 55], ⟨256, true, (124021/1000000)⟩⟩, ⟨.polynomial 13, [36, 74, 71, 17, 84, 11, 55], ⟨247, true, (37661/250000)⟩⟩, ⟨.polynomial 43, [71, 73, 11, 79, 68, 33, 46], ⟨346, true, (8519/62500)⟩⟩, ⟨.polynomial 15, [77, 8, 74, 72, 34, 69, 51], ⟨468, true, (152947/1000000)⟩⟩, ⟨.polynomial 19, [89, 5, 1], ⟨34, true, (200273/500000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (200273/500000)⟩, ⟨468, true, (152947/1000000)⟩, ⟨346, true, (8519/62500)⟩, ⟨247, true, (37661/250000)⟩, ⟨256, true, (124021/1000000)⟩, ⟨137, true, (56073/500000)⟩, ⟨46, true, (85621/500000)⟩, ⟨126, true, (17177/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [59, 90, 11], ⟨56, false, (121883/200000)⟩⟩, ⟨.polynomial 22, [84, 80, 3], ⟨234, true, (5036/15625)⟩⟩, ⟨.polynomial 23, [85, 6, 13], ⟨235, true, (391101/1000000)⟩⟩, ⟨.polynomial 24, [86, 10, 74], ⟨123, true, (40427/125000)⟩⟩, ⟨.polynomial 25, [83, 80, 5], ⟨248, true, (338947/1000000)⟩⟩, ⟨.polynomial 27, [14, 74, 30], ⟨359, true, (367799/1000000)⟩⟩, ⟨.polynomial 28, [19, 5], ⟨59, true, (130367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 93, 28, 27, 4], ⟨357, true, (76569/500000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (76569/500000)⟩, ⟨59, true, (130367/1000000)⟩, ⟨359, true, (367799/1000000)⟩, ⟨248, true, (338947/1000000)⟩, ⟨123, true, (40427/125000)⟩, ⟨235, true, (391101/1000000)⟩, ⟨234, true, (5036/15625)⟩, ⟨56, false, (121883/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 19, 39, 98, 93, 16, 70], ⟨169, true, (105237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 1, 95, 26, 94, 17, 71], ⟨179, true, (96299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 75, 34, 97, 101, 89, 17], ⟨267, true, (19697/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 13, 90, 94, 30, 31, 99], ⟨56, true, (346171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 14, 91, 95, 104, 30, 28], ⟨16, true, (81293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 15, 92, 96, 34, 30, 100], ⟨67, true, (132039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 16, 93, 97, 92, 6, 82], ⟨567, true, (50737/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 78, 38, 93, 13, 90, 89], ⟨347, true, (191641/1000000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (191641/1000000)⟩, ⟨567, true, (50737/500000)⟩, ⟨67, true, (132039/1000000)⟩, ⟨16, true, (81293/500000)⟩, ⟨56, true, (346171/1000000)⟩, ⟨267, true, (19697/200000)⟩, ⟨179, true, (96299/1000000)⟩, ⟨169, true, (105237/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, true, (191641/1000000)⟩, ⟨567, true, (50737/500000)⟩, ⟨67, true, (132039/1000000)⟩, ⟨16, true, (81293/500000)⟩, ⟨56, true, (346171/1000000)⟩, ⟨267, true, (19697/200000)⟩, ⟨179, true, (96299/1000000)⟩, ⟨169, true, (105237/1000000)⟩, ⟨357, true, (76569/500000)⟩, ⟨59, true, (130367/1000000)⟩, ⟨359, true, (367799/1000000)⟩, ⟨248, true, (338947/1000000)⟩, ⟨123, true, (40427/125000)⟩, ⟨234, true, (5036/15625)⟩, ⟨34, true, (200273/500000)⟩, ⟨247, true, (37661/250000)⟩, ⟨137, true, (56073/500000)⟩, ⟨146, true, (346797/1000000)⟩, ⟨14, true, (333259/1000000)⟩, ⟨13, true, (86643/250000)⟩, ⟨25, true, (3161/10000)⟩, ⟨127, true, (168219/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 21, 30, 32, 34, 35, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [29, 40, 21, 54, 55, 23, 17], ⟨467, true, (66131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 43, 17, 1, 11, 44, 40], ⟨579, true, (122157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [27, 43, 47, 2, 21, 20, 63], ⟨17, true, (37219/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [28, 44, 48, 3, 15, 59, 56], ⟨127, true, (1053/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 45, 49, 4, 51, 21, 11], ⟨167, true, (12457/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [27, 0, 6, 45, 25, 73, 72], ⟨27, true, (65733/500000)⟩⟩, ⟨.polynomial 31, [52, 7], ⟨35, true, (175331/250000)⟩⟩, ⟨.polynomial 32, [1, 69, 61], ⟨25, true, (158733/500000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (158733/500000)⟩, ⟨35, true, (175331/250000)⟩, ⟨27, true, (65733/500000)⟩, ⟨167, true, (12457/100000)⟩, ⟨127, true, (1053/6250)⟩, ⟨17, true, (37219/250000)⟩, ⟨579, true, (122157/1000000)⟩, ⟨467, true, (66131/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [74, 11, 55], ⟨13, true, (174293/500000)⟩⟩, ⟨.polynomial 35, [75, 11, 55], ⟨37, true, (318039/1000000)⟩⟩, ⟨.polynomial 36, [73, 7, 52], ⟨14, true, (83719/250000)⟩⟩, ⟨.polynomial 38, [70, 16, 57], ⟨237, true, (56897/200000)⟩⟩, ⟨.polynomial 48, [20, 57, 10], ⟨359, true, (73659/200000)⟩⟩, ⟨.polynomial 40, [55, 12, 8], ⟨146, true, (43729/125000)⟩⟩, ⟨.polynomial 41, [7, 75, 5, 23, 49], ⟨15, true, (13301/100000)⟩⟩, ⟨.polynomial 46, [8, 64, 80, 66, 53], ⟨358, true, (30107/250000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (30107/250000)⟩, ⟨15, true, (13301/100000)⟩, ⟨146, true, (43729/125000)⟩, ⟨359, true, (73659/200000)⟩, ⟨237, true, (56897/200000)⟩, ⟨14, true, (83719/250000)⟩, ⟨37, true, (318039/1000000)⟩, ⟨13, true, (174293/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [9, 63, 82, 64, 52], ⟨356, true, (174081/1000000)⟩⟩, ⟨.polynomial 47, [8, 1, 82, 65, 54], ⟨138, true, (108949/500000)⟩⟩, ⟨.polynomial 6, [9, 57, 79, 66, 51], ⟨139, true, (15547/125000)⟩⟩, ⟨.polynomial 9, [75, 85, 5, 88, 74, 10, 57], ⟨126, true, (137983/1000000)⟩⟩, ⟨.polynomial 42, [77, 80, 64, 87, 31, 24, 48], ⟨46, true, (172073/1000000)⟩⟩, ⟨.polynomial 11, [27, 34, 66, 77, 2, 36, 51], ⟨137, true, (28247/250000)⟩⟩, ⟨.polynomial 13, [36, 76, 73, 16, 86, 10, 59], ⟨247, true, (151579/1000000)⟩⟩, ⟨.polynomial 43, [73, 75, 9, 81, 70, 34, 50], ⟨346, true, (4273/31250)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (4273/31250)⟩, ⟨247, true, (151579/1000000)⟩, ⟨137, true, (28247/250000)⟩, ⟨46, true, (172073/1000000)⟩, ⟨126, true, (137983/1000000)⟩, ⟨139, true, (15547/125000)⟩, ⟨138, true, (108949/500000)⟩, ⟨356, true, (174081/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [79, 6, 76, 74, 35, 71, 55], ⟨468, true, (76551/500000)⟩⟩, ⟨.polynomial 44, [18, 31, 10, 70, 16, 23, 49], ⟨79, true, (34937/250000)⟩⟩, ⟨.polynomial 19, [92, 5, 2], ⟨34, true, (401809/1000000)⟩⟩, ⟨.polynomial 20, [64, 93, 10], ⟨56, false, (304707/500000)⟩⟩, ⟨.polynomial 22, [87, 83, 4], ⟨234, true, (20171/62500)⟩⟩, ⟨.polynomial 24, [88, 9, 76], ⟨123, true, (323983/1000000)⟩⟩, ⟨.polynomial 25, [85, 82, 5], ⟨248, true, (169551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 14, 35, 97, 92, 12, 70], ⟨169, true, (105391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (105391/1000000)⟩, ⟨248, true, (169551/500000)⟩, ⟨123, true, (323983/1000000)⟩, ⟨234, true, (20171/62500)⟩, ⟨56, false, (304707/500000)⟩, ⟨34, true, (401809/1000000)⟩, ⟨79, true, (34937/250000)⟩, ⟨468, true, (76551/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 40, 94, 22, 93, 13, 71], ⟨179, true, (96329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [69, 80, 36, 99, 7, 78, 0], ⟨679, true, (12507/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 76, 31, 97, 101, 89, 14], ⟨267, true, (19711/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 11, 90, 94, 27, 28, 99], ⟨56, true, (346479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 12, 91, 95, 104, 27, 25], ⟨16, true, (81549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 13, 92, 96, 31, 27, 100], ⟨67, true, (132679/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 78, 34, 92, 9, 89, 88], ⟨347, true, (19169/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 79, 35, 93, 94, 62, 25], ⟨467, true, (132621/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (132621/1000000)⟩, ⟨347, true, (19169/100000)⟩, ⟨67, true, (132679/1000000)⟩, ⟨16, true, (81549/500000)⟩, ⟨56, true, (346479/1000000)⟩, ⟨267, true, (19711/200000)⟩, ⟨679, true, (12507/125000)⟩, ⟨179, true, (96329/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨467, true, (132621/1000000)⟩, ⟨347, true, (19169/100000)⟩, ⟨67, true, (132679/1000000)⟩, ⟨16, true, (81549/500000)⟩, ⟨56, true, (346479/1000000)⟩, ⟨267, true, (19711/200000)⟩, ⟨679, true, (12507/125000)⟩, ⟨179, true, (96329/1000000)⟩, ⟨169, true, (105391/1000000)⟩, ⟨248, true, (169551/500000)⟩, ⟨123, true, (323983/1000000)⟩, ⟨234, true, (20171/62500)⟩, ⟨56, false, (304707/500000)⟩, ⟨34, true, (401809/1000000)⟩, ⟨247, true, (151579/1000000)⟩, ⟨137, true, (28247/250000)⟩, ⟨356, true, (174081/1000000)⟩, ⟨358, true, (30107/250000)⟩, ⟨146, true, (43729/125000)⟩, ⟨359, true, (73659/200000)⟩, ⟨14, true, (83719/250000)⟩, ⟨13, true, (174293/500000)⟩, ⟨25, true, (158733/500000)⟩, ⟨35, true, (175331/250000)⟩, ⟨567, true, (50737/500000)⟩, ⟨357, true, (76569/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 23, 24, 26, 27, 29, 31, 32, 33, 41, 48, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 44, 15, 1, 19, 45, 41], ⟨579, true, (12221/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [30, 44, 47, 2, 22, 21, 62], ⟨17, true, (149287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 45, 48, 3, 12, 59, 56], ⟨127, true, (5267/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 46, 49, 4, 51, 21, 11], ⟨167, true, (2499/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [30, 0, 28, 46, 26, 72, 71], ⟨27, true, (6591/50000)⟩⟩, ⟨.polynomial 32, [0, 67, 60], ⟨25, true, (15891/50000)⟩⟩, ⟨.polynomial 34, [72, 9, 54], ⟨13, true, (174549/500000)⟩⟩, ⟨.polynomial 35, [73, 9, 54], ⟨37, true, (318679/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (318679/1000000)⟩, ⟨13, true, (174549/500000)⟩, ⟨25, true, (15891/50000)⟩, ⟨27, true, (6591/50000)⟩, ⟨167, true, (2499/20000)⟩, ⟨127, true, (5267/31250)⟩, ⟨17, true, (149287/1000000)⟩, ⟨579, true, (12221/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [71, 6, 52], ⟨14, true, (335287/1000000)⟩⟩, ⟨.polynomial 38, [68, 14, 56], ⟨237, true, (56911/200000)⟩⟩, ⟨.polynomial 48, [35, 56, 9], ⟨359, true, (92087/250000)⟩⟩, ⟨.polynomial 40, [55, 11, 7], ⟨146, true, (350571/1000000)⟩⟩, ⟨.polynomial 45, [36, 11, 18], ⟨569, true, (16187/50000)⟩⟩, ⟨.polynomial 47, [6, 30, 78, 62, 52], ⟨138, true, (13623/62500)⟩⟩, ⟨.polynomial 6, [7, 55, 75, 63, 50], ⟨139, true, (124449/1000000)⟩⟩, ⟨.polynomial 9, [72, 81, 3, 84, 71, 8, 55], ⟨126, true, (138123/1000000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (138123/1000000)⟩, ⟨139, true, (124449/1000000)⟩, ⟨138, true, (13623/62500)⟩, ⟨569, true, (16187/50000)⟩, ⟨146, true, (350571/1000000)⟩, ⟨359, true, (92087/250000)⟩, ⟨237, true, (56911/200000)⟩, ⟨14, true, (335287/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [23, 27, 62, 73, 1, 30, 49], ⟨137, true, (113191/1000000)⟩⟩, ⟨.polynomial 13, [30, 72, 69, 12, 81, 7, 56], ⟨247, true, (75893/500000)⟩⟩, ⟨.polynomial 43, [69, 71, 6, 76, 66, 27, 49], ⟨346, true, (136837/1000000)⟩⟩, ⟨.polynomial 15, [75, 5, 72, 70, 28, 67, 53], ⟨468, true, (76567/500000)⟩⟩, ⟨.polynomial 22, [79, 76, 1], ⟨234, true, (322837/1000000)⟩⟩, ⟨.polynomial 24, [80, 5, 69], ⟨123, true, (324123/1000000)⟩⟩, ⟨.polynomial 25, [78, 75, 2], ⟨248, true, (169567/500000)⟩⟩, ⟨.polynomial 28, [10, 35], ⟨59, true, (130883/1000000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (130883/1000000)⟩, ⟨248, true, (169567/500000)⟩, ⟨123, true, (324123/1000000)⟩, ⟨234, true, (322837/1000000)⟩, ⟨468, true, (76567/500000)⟩, ⟨346, true, (136837/1000000)⟩, ⟨247, true, (75893/500000)⟩, ⟨137, true, (113191/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 40, 28, 90, 85, 9, 65], ⟨169, true, (105431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 50, 87, 17, 86, 10, 66], ⟨179, true, (6021/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 7, 82, 85, 20, 49, 90], ⟨56, true, (173279/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 8, 83, 86, 95, 20, 18], ⟨16, true, (40807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 9, 84, 87, 23, 20, 91], ⟨67, true, (132849/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 71, 26, 84, 8, 81, 80], ⟨347, true, (191701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [62, 72, 27, 85, 86, 57, 18], ⟨467, true, (33177/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 75, 14, 1, 20, 76, 72], ⟨579, true, (24443/200000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (24443/200000)⟩, ⟨467, true, (33177/250000)⟩, ⟨347, true, (191701/1000000)⟩, ⟨67, true, (132849/1000000)⟩, ⟨16, true, (40807/250000)⟩, ⟨56, true, (173279/500000)⟩, ⟨179, true, (6021/62500)⟩, ⟨169, true, (105431/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨579, true, (24443/200000)⟩, ⟨467, true, (33177/250000)⟩, ⟨347, true, (191701/1000000)⟩, ⟨67, true, (132849/1000000)⟩, ⟨16, true, (40807/250000)⟩, ⟨56, true, (173279/500000)⟩, ⟨179, true, (6021/62500)⟩, ⟨169, true, (105431/1000000)⟩, ⟨59, true, (130883/1000000)⟩, ⟨248, true, (169567/500000)⟩, ⟨123, true, (324123/1000000)⟩, ⟨234, true, (322837/1000000)⟩, ⟨247, true, (75893/500000)⟩, ⟨146, true, (350571/1000000)⟩, ⟨14, true, (335287/1000000)⟩, ⟨13, true, (174549/500000)⟩, ⟨25, true, (15891/50000)⟩, ⟨56, false, (304707/500000)⟩, ⟨356, true, (174081/1000000)⟩, ⟨358, true, (30107/250000)⟩, ⟨35, true, (175331/250000)⟩, ⟨567, true, (50737/500000)⟩, ⟨357, true, (76569/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 20, 23, 25, 26, 44, 48, 49, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [26, 40, 43, 2, 15, 14, 58], ⟨17, true, (149391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [27, 41, 44, 3, 11, 55, 52], ⟨127, true, (2107/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 42, 45, 4, 47, 15, 9], ⟨167, true, (125043/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [26, 0, 24, 42, 19, 68, 67], ⟨27, true, (13191/100000)⟩⟩, ⟨.polynomial 32, [0, 63, 56], ⟨25, true, (31791/100000)⟩⟩, ⟨.polynomial 34, [68, 9, 50], ⟨13, true, (87307/250000)⟩⟩, ⟨.polynomial 35, [69, 9, 50], ⟨37, true, (318849/1000000)⟩⟩, ⟨.polynomial 36, [67, 6, 48], ⟨14, true, (335391/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (335391/1000000)⟩, ⟨37, true, (318849/1000000)⟩, ⟨13, true, (87307/250000)⟩, ⟨25, true, (31791/100000)⟩, ⟨27, true, (13191/100000)⟩, ⟨167, true, (125043/1000000)⟩, ⟨127, true, (2107/12500)⟩, ⟨17, true, (149391/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [30, 51, 8], ⟨359, true, (368353/1000000)⟩⟩, ⟨.polynomial 40, [50, 10, 6], ⟨146, true, (350751/1000000)⟩⟩, ⟨.polynomial 41, [30, 68, 4, 18, 44], ⟨15, true, (133327/1000000)⟩⟩, ⟨.polynomial 47, [5, 30, 73, 57, 47], ⟨138, true, (108993/500000)⟩⟩, ⟨.polynomial 6, [6, 50, 70, 58, 45], ⟨139, true, (124467/1000000)⟩⟩, ⟨.polynomial 9, [67, 76, 3, 79, 66, 7, 50], ⟨126, true, (69079/500000)⟩⟩, ⟨.polynomial 11, [20, 25, 57, 68, 1, 26, 44], ⟨137, true, (56619/500000)⟩⟩, ⟨.polynomial 43, [63, 65, 5, 70, 60, 24, 43], ⟨346, true, (6843/50000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (6843/50000)⟩, ⟨137, true, (56619/500000)⟩, ⟨126, true, (69079/500000)⟩, ⟨139, true, (124467/1000000)⟩, ⟨138, true, (108993/500000)⟩, ⟨15, true, (133327/1000000)⟩, ⟨146, true, (350751/1000000)⟩, ⟨359, true, (368353/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [69, 4, 66, 64, 25, 61, 47], ⟨468, true, (153141/1000000)⟩⟩, ⟨.polynomial 44, [37, 23, 6, 60, 11, 17, 42], ⟨79, true, (34981/250000)⟩⟩, ⟨.polynomial 22, [74, 71, 2], ⟨234, true, (16143/50000)⟩⟩, ⟨.polynomial 24, [75, 5, 64], ⟨123, true, (162079/500000)⟩⟩, ⟨.polynomial 25, [73, 70, 3], ⟨248, true, (339141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 39, 26, 84, 79, 8, 59], ⟨169, true, (105441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 44, 81, 15, 80, 9, 60], ⟨179, true, (48169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 68, 27, 86, 5, 66, 0], ⟨679, true, (50041/500000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (50041/500000)⟩, ⟨179, true, (48169/500000)⟩, ⟨169, true, (105441/1000000)⟩, ⟨248, true, (339141/1000000)⟩, ⟨123, true, (162079/500000)⟩, ⟨234, true, (16143/50000)⟩, ⟨79, true, (34981/250000)⟩, ⟨468, true, (153141/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 8, 77, 80, 19, 44, 85], ⟨56, true, (173289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 9, 78, 81, 90, 19, 17], ⟨16, true, (163261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 10, 79, 82, 22, 19, 86], ⟨67, true, (132893/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 66, 25, 79, 8, 76, 75], ⟨347, true, (23963/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 67, 26, 80, 81, 52, 18], ⟨467, true, (132729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 70, 14, 1, 20, 71, 67], ⟨579, true, (15277/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 70, 73, 2, 24, 22, 88], ⟨17, true, (74709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 71, 74, 3, 11, 85, 82], ⟨127, true, (42141/250000)⟩⟩]
def state29 : List Endpoint := [⟨127, true, (42141/250000)⟩, ⟨17, true, (74709/500000)⟩, ⟨579, true, (15277/125000)⟩, ⟨467, true, (132729/1000000)⟩, ⟨347, true, (23963/125000)⟩, ⟨67, true, (132893/1000000)⟩, ⟨16, true, (163261/1000000)⟩, ⟨56, true, (173289/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨127, true, (42141/250000)⟩, ⟨17, true, (74709/500000)⟩, ⟨579, true, (15277/125000)⟩, ⟨467, true, (132729/1000000)⟩, ⟨347, true, (23963/125000)⟩, ⟨67, true, (132893/1000000)⟩, ⟨16, true, (163261/1000000)⟩, ⟨56, true, (173289/500000)⟩, ⟨679, true, (50041/500000)⟩, ⟨169, true, (105441/1000000)⟩, ⟨248, true, (339141/1000000)⟩, ⟨146, true, (350751/1000000)⟩, ⟨25, true, (31791/100000)⟩, ⟨56, false, (304707/500000)⟩, ⟨356, true, (174081/1000000)⟩, ⟨358, true, (30107/250000)⟩, ⟨35, true, (175331/250000)⟩, ⟨567, true, (50737/500000)⟩, ⟨357, true, (76569/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 22, 27, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [22, 35, 37, 4, 39, 11, 9], ⟨167, true, (25013/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [20, 0, 18, 35, 13, 60, 59], ⟨27, true, (131933/1000000)⟩⟩, ⟨.polynomial 32, [0, 55, 48], ⟨25, true, (317933/1000000)⟩⟩, ⟨.polynomial 34, [60, 9, 42], ⟨13, true, (349261/1000000)⟩⟩, ⟨.polynomial 35, [61, 9, 42], ⟨37, true, (318893/1000000)⟩⟩, ⟨.polynomial 36, [59, 6, 41], ⟨14, true, (167709/500000)⟩⟩, ⟨.polynomial 48, [24, 43, 8], ⟨359, true, (184177/500000)⟩⟩, ⟨.polynomial 40, [43, 10, 6], ⟨146, true, (175397/500000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (175397/500000)⟩, ⟨359, true, (184177/500000)⟩, ⟨14, true, (167709/500000)⟩, ⟨37, true, (318893/1000000)⟩, ⟨13, true, (349261/1000000)⟩, ⟨25, true, (317933/1000000)⟩, ⟨27, true, (131933/1000000)⟩, ⟨167, true, (25013/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [25, 10, 16], ⟨569, true, (80943/250000)⟩⟩, ⟨.polynomial 47, [5, 24, 65, 49, 40], ⟨138, true, (21799/100000)⟩⟩, ⟨.polynomial 6, [6, 43, 62, 50, 38], ⟨139, true, (124471/1000000)⟩⟩, ⟨.polynomial 9, [59, 68, 3, 71, 58, 7, 43], ⟨126, true, (138167/1000000)⟩⟩, ⟨.polynomial 43, [54, 56, 4, 61, 51, 22, 36], ⟨346, true, (68433/500000)⟩⟩, ⟨.polynomial 15, [60, 3, 57, 55, 23, 52, 39], ⟨468, true, (76571/500000)⟩⟩, ⟨.polynomial 24, [64, 2, 53], ⟨123, true, (324167/1000000)⟩⟩, ⟨.polynomial 25, [62, 59, 1], ⟨248, true, (169571/500000)⟩⟩]
def state31 : List Endpoint := [⟨248, true, (169571/500000)⟩, ⟨123, true, (324167/1000000)⟩, ⟨468, true, (76571/500000)⟩, ⟨346, true, (68433/500000)⟩, ⟨126, true, (138167/1000000)⟩, ⟨139, true, (124471/1000000)⟩, ⟨138, true, (21799/100000)⟩, ⟨569, true, (80943/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [7, 29], ⟨59, true, (8181/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 31, 24, 74, 69, 6, 50], ⟨169, true, (26361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 36, 71, 13, 70, 7, 51], ⟨179, true, (96339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 6, 66, 69, 16, 35, 74], ⟨56, true, (43323/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 7, 67, 70, 79, 16, 14], ⟨16, true, (163269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 8, 68, 71, 19, 16, 75], ⟨67, true, (16613/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [47, 56, 22, 68, 69, 42, 14], ⟨467, true, (66367/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [45, 58, 60, 27, 19, 17, 75], ⟨17, true, (9339/62500)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (9339/62500)⟩, ⟨467, true, (66367/500000)⟩, ⟨67, true, (16613/125000)⟩, ⟨16, true, (163269/1000000)⟩, ⟨56, true, (43323/125000)⟩, ⟨179, true, (96339/1000000)⟩, ⟨169, true, (26361/250000)⟩, ⟨59, true, (8181/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 59, 61, 28, 9, 72, 69], ⟨127, true, (33713/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 60, 62, 29, 64, 17, 7], ⟨167, true, (125071/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [45, 0, 43, 60, 23, 85, 84], ⟨27, true, (65969/500000)⟩⟩, ⟨.polynomial 32, [0, 80, 73], ⟨25, true, (158969/500000)⟩⟩, ⟨.polynomial 34, [85, 7, 67], ⟨13, true, (349269/1000000)⟩⟩, ⟨.polynomial 35, [86, 7, 67], ⟨37, true, (39863/125000)⟩⟩, ⟨.polynomial 36, [84, 6, 66], ⟨14, true, (5241/15625)⟩⟩, ⟨.polynomial 40, [67, 8, 5], ⟨146, true, (70161/200000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (70161/200000)⟩, ⟨14, true, (5241/15625)⟩, ⟨37, true, (39863/125000)⟩, ⟨13, true, (349269/1000000)⟩, ⟨25, true, (158969/500000)⟩, ⟨27, true, (65969/500000)⟩, ⟨167, true, (125071/1000000)⟩, ⟨127, true, (33713/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨146, true, (70161/200000)⟩, ⟨14, true, (5241/15625)⟩, ⟨37, true, (39863/125000)⟩, ⟨13, true, (349269/1000000)⟩, ⟨25, true, (158969/500000)⟩, ⟨27, true, (65969/500000)⟩, ⟨127, true, (33713/200000)⟩, ⟨16, true, (163269/1000000)⟩, ⟨56, true, (43323/125000)⟩, ⟨179, true, (96339/1000000)⟩, ⟨59, true, (8181/62500)⟩, ⟨248, true, (169571/500000)⟩, ⟨359, true, (184177/500000)⟩, ⟨579, true, (15277/125000)⟩, ⟨356, true, (174081/1000000)⟩, ⟨358, true, (30107/250000)⟩, ⟨35, true, (175331/250000)⟩, ⟨567, true, (50737/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 15, 16, 25, 34, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [16, 50, 3, 10, 28], ⟨15, true, (133339/1000000)⟩⟩, ⟨.polynomial 6, [4, 33, 51, 40, 28], ⟨139, true, (124473/1000000)⟩⟩, ⟨.polynomial 43, [43, 45, 2, 49, 40, 13, 25], ⟨346, true, (136867/1000000)⟩⟩, ⟨.polynomial 44, [19, 12, 2, 39, 6, 16, 23], ⟨79, true, (69967/500000)⟩⟩, ⟨.polynomial 22, [52, 49, 1], ⟨234, true, (322867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [35, 19, 13, 58, 55, 3, 37], ⟨169, true, (21089/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [35, 44, 13, 59, 2, 42, 15], ⟨679, true, (25021/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [33, 4, 52, 55, 62, 10, 8], ⟨16, true, (163271/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (163271/1000000)⟩, ⟨679, true, (25021/250000)⟩, ⟨169, true, (21089/200000)⟩, ⟨234, true, (322867/1000000)⟩, ⟨79, true, (69967/500000)⟩, ⟨346, true, (136867/1000000)⟩, ⟨139, true, (124473/1000000)⟩, ⟨15, true, (133339/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 5, 53, 56, 13, 10, 59], ⟨67, true, (132907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [33, 42, 15, 53, 4, 51, 50], ⟨347, true, (38341/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 43, 16, 54, 55, 29, 10], ⟨467, true, (2074/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [32, 45, 47, 1, 14, 12, 61], ⟨17, true, (74713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 46, 48, 2, 50, 12, 6], ⟨167, true, (7817/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [31, 0, 30, 46, 17, 68, 67], ⟨27, true, (6597/50000)⟩⟩, ⟨.polynomial 34, [67, 6, 52], ⟨13, true, (349271/1000000)⟩⟩, ⟨.polynomial 35, [68, 6, 52], ⟨37, true, (318907/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (318907/1000000)⟩, ⟨13, true, (349271/1000000)⟩, ⟨27, true, (6597/50000)⟩, ⟨167, true, (7817/62500)⟩, ⟨17, true, (74713/500000)⟩, ⟨467, true, (2074/15625)⟩, ⟨347, true, (38341/200000)⟩, ⟨67, true, (132907/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (318907/1000000)⟩, ⟨13, true, (349271/1000000)⟩, ⟨27, true, (6597/50000)⟩, ⟨167, true, (7817/62500)⟩, ⟨17, true, (74713/500000)⟩, ⟨467, true, (2074/15625)⟩, ⟨679, true, (25021/250000)⟩, ⟨179, true, (96339/1000000)⟩, ⟨248, true, (169571/500000)⟩, ⟨359, true, (184177/500000)⟩, ⟨579, true, (15277/125000)⟩, ⟨358, true, (30107/250000)⟩, ⟨567, true, (50737/500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 9, 25, 27, 28, 29, 31, 33, 38, 39, 41, 42, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [35, 4, 21], ⟨14, true, (167713/500000)⟩⟩, ⟨.polynomial 40, [22, 6, 4], ⟨146, true, (43851/125000)⟩⟩, ⟨.polynomial 45, [14, 12, 8], ⟨569, true, (161887/500000)⟩⟩, ⟨.polynomial 47, [4, 14, 39, 28, 20], ⟨138, true, (27249/125000)⟩⟩, ⟨.polynomial 9, [35, 41, 2, 43, 34, 5, 22], ⟨126, true, (13817/100000)⟩⟩, ⟨.polynomial 43, [32, 33, 3, 37, 29, 13, 19], ⟨346, true, (34217/250000)⟩⟩, ⟨.polynomial 15, [36, 2, 34, 33, 14, 30, 21], ⟨468, true, (153143/1000000)⟩⟩, ⟨.polynomial 22, [40, 37, 1], ⟨234, true, (80717/250000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (80717/250000)⟩, ⟨468, true, (153143/1000000)⟩, ⟨346, true, (34217/250000)⟩, ⟨126, true, (13817/100000)⟩, ⟨138, true, (27249/125000)⟩, ⟨569, true, (161887/500000)⟩, ⟨146, true, (43851/125000)⟩, ⟨14, true, (167713/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 24, [41, 3, 32], ⟨123, true, (32417/100000)⟩⟩, ⟨.polynomial 25, [39, 37, 2], ⟨248, true, (339143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [26, 4, 40, 43, 48, 11, 9], ⟨16, true, (20409/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [27, 5, 41, 44, 13, 11, 46], ⟨67, true, (33227/250000)⟩⟩, ⟨.polynomial 34, [49, 1, 36], ⟨13, true, (43659/125000)⟩⟩, ⟨.polynomial 35, [50, 1, 36], ⟨37, true, (79727/250000)⟩⟩, ⟨.polynomial 49, [6, 21, 45, 36, 5, 34, 27], ⟨279, true, (31521/250000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (31521/250000)⟩, ⟨37, true, (79727/250000)⟩, ⟨13, true, (43659/125000)⟩, ⟨67, true, (33227/250000)⟩, ⟨16, true, (20409/125000)⟩, ⟨248, true, (339143/1000000)⟩, ⟨123, true, (32417/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-43659/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-339143/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-184177/500000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161887/500000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-31521/250000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-79727/250000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (43659/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((43659/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (339143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((339143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (184177/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((184177/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161887/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161887/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (31521/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((31521/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (79727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((79727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123591/1000000),(59719/125000)), ((12353/100000),(92939/200000)), ((282769/500000),(87601/100000)), ((53011/100000),(87601/100000)), ((530093/1000000),(87601/100000)), ((53011/100000),(876409/1000000)), ((353329/1000000),(129273/200000)), ((123591/1000000),(98029/250000)), ((124807/500000),(346977/500000)), ((389727/1000000),(783341/1000000)), ((734067/1000000),1), ((126027/1000000),(61143/125000)), ((12353/100000),(506653/1000000)), ((140501/200000),1)]

def box0 : Box := [((31/251),(478007/1000000)), ((31/251),(232729/500000)), ((22613/40000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(392483/1000000)), ((249589/1000000),(694503/1000000)), ((389489/1000000),(156699/200000)), ((732679/1000000),1), ((3937/31250),(489563/1000000)), ((31/251),(253549/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(478007/1000000)⟩, ⟨1,11,false,(489563/1000000)⟩, ⟨2,12,false,(508141/1000000)⟩, ⟨3,12,false,(253549/500000)⟩, ⟨4,8,true,(249589/1000000)⟩, ⟨5,7,false,(392483/1000000)⟩, ⟨6,9,true,(389489/1000000)⟩, ⟨7,11,true,(3937/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(478007/1000000)), ((31/251),(11623/25000)), ((22613/40000),(175217/200000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((70637/200000),(10101/15625)), ((4943/40000),(392483/1000000)), ((249589/1000000),(694387/1000000)), ((389489/1000000),(156699/200000)), ((183477/250000),1), ((3937/31250),(489563/1000000)), ((31/251),(507069/1000000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(175217/200000)⟩, ⟨8,10,true,(183477/250000)⟩, ⟨9,7,true,(4943/40000)⟩, ⟨3,12,false,(507069/1000000)⟩, ⟨10,6,false,(10101/15625)⟩, ⟨11,1,false,(11623/25000)⟩, ⟨11,6,true,(70637/200000)⟩, ⟨12,8,false,(694387/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4943/40000),(478007/1000000)), ((12353/100000),(11623/25000)), ((282697/500000),(175217/200000)), ((529671/1000000),(35057/40000)), ((529671/1000000),(175217/200000)), ((529671/1000000),(35057/40000)), ((70637/200000),(10101/15625)), ((4943/40000),(392483/1000000)), ((249589/1000000),(694387/1000000)), ((389629/1000000),(156699/200000)), ((183477/250000),1), ((3937/31250),(489563/1000000)), ((12353/100000),(507069/1000000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨6,9,true,(389629/1000000)⟩, ⟨13,4,false,(175217/200000)⟩, ⟨14,0,true,(4943/40000)⟩, ⟨15,3,false,(35057/40000)⟩, ⟨16,5,false,(35057/40000)⟩, ⟨17,12,true,(12353/100000)⟩, ⟨18,1,true,(12353/100000)⟩, ⟨19,2,true,(282697/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4943/40000),(59719/125000)), ((12353/100000),(11623/25000)), ((282697/500000),(87601/100000)), ((530093/1000000),(175217/200000)), ((529671/1000000),(175217/200000)), ((530093/1000000),(35057/40000)), ((70637/200000),(10101/15625)), ((4943/40000),(392483/1000000)), ((249589/1000000),(694387/1000000)), ((389629/1000000),(156699/200000)), ((183477/250000),1), ((126027/1000000),(61143/125000)), ((12353/100000),(507069/1000000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(175217/200000)⟩, ⟨21,5,true,(529931/1000000)⟩, ⟨22,3,true,(530093/1000000)⟩, ⟨23,5,true,(530093/1000000)⟩, ⟨7,11,true,(126027/1000000)⟩, ⟨0,0,false,(59719/125000)⟩, ⟨1,11,false,(61143/125000)⟩, ⟨8,2,false,(87601/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((4943/40000),(59719/125000)), ((12353/100000),(11623/25000)), ((282697/500000),(87601/100000)), ((530093/1000000),(175217/200000)), ((529671/1000000),(175217/200000)), ((530093/1000000),(35057/40000)), ((70637/200000),(129273/200000)), ((123591/1000000),(98029/250000)), ((124807/500000),(694387/1000000)), ((389629/1000000),(783341/1000000)), ((734067/1000000),1), ((126027/1000000),(61143/125000)), ((12353/100000),(506653/1000000)), ((140501/200000),1)]
def cutGroup4 : List Cut := [⟨8,10,true,(734067/1000000)⟩, ⟨24,13,true,(140501/200000)⟩, ⟨9,7,true,(123591/1000000)⟩, ⟨3,12,false,(506653/1000000)⟩, ⟨10,6,false,(129273/200000)⟩, ⟨4,8,true,(124807/500000)⟩, ⟨25,9,false,(783341/1000000)⟩, ⟨5,7,false,(98029/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123591/1000000),(59719/125000)), ((12353/100000),(92939/200000)), ((282769/500000),(87601/100000)), ((530093/1000000),(175217/200000)), ((529671/1000000),(87601/100000)), ((530093/1000000),(876409/1000000)), ((353329/1000000),(129273/200000)), ((123591/1000000),(98029/250000)), ((124807/500000),(346977/500000)), ((389727/1000000),(783341/1000000)), ((734067/1000000),1), ((126027/1000000),(61143/125000)), ((12353/100000),(506653/1000000)), ((140501/200000),1)]
def cutGroup5 : List Cut := [⟨11,1,false,(92939/200000)⟩, ⟨11,6,true,(353329/1000000)⟩, ⟨12,8,false,(346977/500000)⟩, ⟨6,9,true,(389727/1000000)⟩, ⟨13,4,false,(87601/100000)⟩, ⟨14,0,true,(123591/1000000)⟩, ⟨16,5,false,(876409/1000000)⟩, ⟨19,2,true,(282769/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨20,3,false,(87601/100000)⟩, ⟨20,4,true,(530093/1000000)⟩, ⟨22,3,true,(53011/100000)⟩, ⟨23,5,true,(53011/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact coordinate_bounds p hbox hs hstate37


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21071403739/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-68498107881/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((924341983/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((41076723657/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-68997/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-126527001363/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((7084596567/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨359, false, (4703/6250)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨259, false, (4703/6250)⟩, ⟨258, false, (825232084799/1000000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (87635971153/100000000000)⟩, ⟨237, false, (3684052723/6250000000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨235, false, (4703/6250)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨14, false, (376409/500000)⟩, ⟨45, false, (660916123733/1000000000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨25, false, (16530039097/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨245, true, (3499778937/20000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (176746471111/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (4703/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((4703/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (87601/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87601/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10270817851/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10270817851/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (438091675169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((438091675169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (16571403091/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((16571403091/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (4703/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((4703/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (825232084799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((825232084799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (165035033567/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((165035033567/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (87647/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((87647/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (87635971153/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((87635971153/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (3684052723/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((3684052723/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (4121751527/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((4121751527/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (4703/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((4703/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (411987503/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((411987503/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32973804809/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32973804809/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376409/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376409/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (660916123733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((660916123733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (830360799013/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((830360799013/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32973804809/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32973804809/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87601/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87601/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41331499529/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41331499529/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16530039097/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16530039097/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (123802507107/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-123802507107/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106894736599/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106894736599/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53011/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53011/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (12399/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-12399/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (53011/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-53011/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (3499778937/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-3499778937/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (176746471111/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-176746471111/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 66, 59], ⟨357, false, (50401/100000)⟩⟩, ⟨.polynomial 1, [74, 48, 72, 50, 5], ⟨24, true, (26227/125000)⟩⟩, ⟨.polynomial 2, [72, 41, 69, 44, 20], ⟨346, true, (62303/500000)⟩⟩, ⟨.polynomial 3, [71, 44, 68, 45, 23], ⟨138, true, (52577/250000)⟩⟩, ⟨.polynomial 4, [73, 43, 71, 44, 22], ⟨356, true, (4331/25000)⟩⟩, ⟨.polynomial 5, [74, 51, 64, 60, 26], ⟨357, true, (27371/200000)⟩⟩, ⟨.polynomial 6, [74, 31, 64, 46, 20], ⟨139, true, (28679/250000)⟩⟩, ⟨.polynomial 7, [73, 53, 66, 60, 6], ⟨27, true, (51481/500000)⟩⟩]
def state0 : List Endpoint := [⟨27, true, (51481/500000)⟩, ⟨139, true, (28679/250000)⟩, ⟨357, true, (27371/200000)⟩, ⟨356, true, (4331/25000)⟩, ⟨138, true, (52577/250000)⟩, ⟨346, true, (62303/500000)⟩, ⟨24, true, (26227/125000)⟩, ⟨357, false, (50401/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 74, 43, 83, 54, 78, 27], ⟨247, true, (103133/1000000)⟩⟩, ⟨.polynomial 9, [58, 76, 41, 84, 57, 77, 29], ⟨126, true, (122417/1000000)⟩⟩, ⟨.polynomial 10, [78, 58, 49, 8, 77, 59, 23], ⟨16, true, (71877/500000)⟩⟩, ⟨.polynomial 11, [33, 67, 48, 60, 4, 2, 19], ⟨137, true, (99351/1000000)⟩⟩, ⟨.polynomial 12, [55, 84, 75, 66, 81, 60, 32], ⟨256, true, (15427/125000)⟩⟩, ⟨.polynomial 13, [83, 59, 56, 5, 76, 66, 32], ⟨247, true, (140959/1000000)⟩⟩, ⟨.polynomial 14, [12, 9, 62, 83, 86, 57, 26], ⟨46, true, (149401/1000000)⟩⟩, ⟨.polynomial 15, [63, 11, 59, 57, 62, 54, 26], ⟨468, true, (71879/500000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (71879/500000)⟩, ⟨46, true, (149401/1000000)⟩, ⟨247, true, (140959/1000000)⟩, ⟨256, true, (15427/125000)⟩, ⟨137, true, (99351/1000000)⟩, ⟨16, true, (71877/500000)⟩, ⟨126, true, (122417/1000000)⟩, ⟨247, true, (103133/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 53, 62, 80, 75, 67, 16], ⟨27, true, (20689/200000)⟩⟩, ⟨.polynomial 17, [70, 47, 54, 66, 68, 48, 20], ⟨279, true, (57747/500000)⟩⟩, ⟨.polynomial 18, [1, 77, 64], ⟨25, true, (57889/200000)⟩⟩, ⟨.polynomial 19, [86, 4, 16], ⟨34, true, (367007/1000000)⟩⟩, ⟨.polynomial 20, [39, 87, 15], ⟨56, false, (60977/100000)⟩⟩, ⟨.polynomial 21, [88, 10, 60], ⟨13, true, (164877/500000)⟩⟩, ⟨.polynomial 22, [76, 70, 19], ⟨234, true, (155303/500000)⟩⟩, ⟨.polynomial 23, [77, 10, 18], ⟨235, true, (48707/125000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (48707/125000)⟩, ⟨234, true, (155303/500000)⟩, ⟨13, true, (164877/500000)⟩, ⟨56, false, (60977/100000)⟩, ⟨34, true, (367007/1000000)⟩, ⟨25, true, (57889/200000)⟩, ⟨279, true, (57747/500000)⟩, ⟨27, true, (20689/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 14, 63], ⟨123, true, (308417/1000000)⟩⟩, ⟨.polynomial 25, [73, 69, 9], ⟨248, true, (164879/500000)⟩⟩, ⟨.polynomial 26, [72, 8, 49], ⟨259, true, (150747/500000)⟩⟩, ⟨.polynomial 27, [21, 64, 50], ⟨359, true, (64571/200000)⟩⟩, ⟨.polynomial 28, [52, 7], ⟨59, true, (112699/1000000)⟩⟩, ⟨.polynomial 29, [4, 39], ⟨127, true, (32677/250000)⟩⟩, ⟨.polynomial 30, [7], ⟨123, true, (155303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 77, 90, 14, 100, 7], ⟨357, true, (152419/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (152419/1000000)⟩, ⟨123, true, (155303/500000)⟩, ⟨127, true, (32677/250000)⟩, ⟨59, true, (112699/1000000)⟩, ⟨359, true, (64571/200000)⟩, ⟨259, true, (150747/500000)⟩, ⟨248, true, (164879/500000)⟩, ⟨123, true, (308417/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 27, 92, 99, 90, 25, 57], ⟨169, true, (24979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 1, 92, 99, 91, 26, 58], ⟨179, true, (19061/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 73, 23, 101, 14, 76], ⟨346, true, (7907/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 74, 24, 102, 98, 78, 71], ⟨456, true, (145729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [54, 75, 25, 103, 50, 37], ⟨156, false, (721939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [53, 72, 96, 98, 109, 85, 24], ⟨267, true, (97279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 3, 86, 92, 19, 107, 101], ⟨56, true, (169777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 4, 87, 93, 112, 17, 101], ⟨16, true, (152643/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (152643/1000000)⟩, ⟨56, true, (169777/500000)⟩, ⟨267, true, (97279/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨456, true, (145729/1000000)⟩, ⟨346, true, (7907/62500)⟩, ⟨179, true, (19061/200000)⟩, ⟨169, true, (24979/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (152643/1000000)⟩, ⟨56, true, (169777/500000)⟩, ⟨267, true, (97279/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨456, true, (145729/1000000)⟩, ⟨346, true, (7907/62500)⟩, ⟨179, true, (19061/200000)⟩, ⟨169, true, (24979/250000)⟩, ⟨357, true, (152419/1000000)⟩, ⟨123, true, (155303/500000)⟩, ⟨127, true, (32677/250000)⟩, ⟨59, true, (112699/1000000)⟩, ⟨359, true, (64571/200000)⟩, ⟨259, true, (150747/500000)⟩, ⟨248, true, (164879/500000)⟩, ⟨235, true, (48707/125000)⟩, ⟨234, true, (155303/500000)⟩, ⟨13, true, (164877/500000)⟩, ⟨25, true, (57889/200000)⟩, ⟨279, true, (57747/500000)⟩, ⟨27, true, (20689/200000)⟩, ⟨46, true, (149401/1000000)⟩, ⟨247, true, (140959/1000000)⟩, ⟨256, true, (15427/125000)⟩, ⟨137, true, (99351/1000000)⟩, ⟨356, true, (4331/25000)⟩, ⟨359, false, (4703/6250)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨259, false, (4703/6250)⟩, ⟨258, false, (825232084799/1000000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (87635971153/100000000000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨235, false, (4703/6250)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨14, false, (376409/500000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨25, false, (16530039097/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨245, true, (3499778937/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 94, 97, 98, 99, 101, 102, 103, 105, 106, 107, 111, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 5, 66, 70, 20, 78, 74], ⟨67, true, (60623/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 6, 67, 71, 66, 9, 55], ⟨567, true, (101383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [39, 27, 25, 72, 16, 62, 55], ⟨468, true, (147507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 54, 13, 25, 16, 55, 49], ⟨579, true, (921/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 51, 14, 69, 20, 66, 65], ⟨347, true, (190793/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [36, 1, 24, 70, 71, 9, 55], ⟨467, true, (124081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [35, 57, 30, 1, 18, 58, 52], ⟨579, true, (117397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 56, 63, 2, 24, 82, 79], ⟨17, true, (140849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (140849/1000000)⟩, ⟨579, true, (117397/1000000)⟩, ⟨467, true, (124081/1000000)⟩, ⟨347, true, (190793/1000000)⟩, ⟨579, true, (921/8000)⟩, ⟨468, true, (147507/1000000)⟩, ⟨567, true, (101383/1000000)⟩, ⟨67, true, (60623/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 57, 64, 3, 17, 75, 72], ⟨127, true, (167103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [35, 2, 65, 17, 67, 57, 16], ⟨167, true, (29347/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [13, 0, 8, 57, 28, 92, 91], ⟨27, true, (62471/500000)⟩⟩, ⟨.polynomial 31, [68, 9], ⟨35, true, (701233/1000000)⟩⟩, ⟨.polynomial 32, [1, 85, 77], ⟨25, true, (155471/500000)⟩⟩, ⟨.polynomial 33, [92, 34, 18], ⟨34, true, (368913/1000000)⟩⟩, ⟨.polynomial 34, [93, 14, 72], ⟨13, true, (338643/1000000)⟩⟩, ⟨.polynomial 35, [94, 14, 72], ⟨37, true, (153623/500000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (153623/500000)⟩, ⟨13, true, (338643/1000000)⟩, ⟨34, true, (368913/1000000)⟩, ⟨25, true, (155471/500000)⟩, ⟨35, true, (701233/1000000)⟩, ⟨27, true, (62471/500000)⟩, ⟨167, true, (29347/250000)⟩, ⟨127, true, (167103/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [90, 8, 67], ⟨14, true, (326849/1000000)⟩⟩, ⟨.polynomial 37, [87, 83, 22], ⟨234, true, (4883/15625)⟩⟩, ⟨.polynomial 38, [88, 20, 75], ⟨237, true, (283279/1000000)⟩⟩, ⟨.polynomial 39, [85, 82, 16], ⟨248, true, (333507/1000000)⟩⟩, ⟨.polynomial 40, [71, 14, 10], ⟨146, true, (334469/1000000)⟩⟩, ⟨.polynomial 41, [9, 93, 6, 32, 62], ⟨15, true, (124499/1000000)⟩⟩, ⟨.polynomial 1, [104, 2, 102, 89, 52], ⟨24, true, (107967/500000)⟩⟩, ⟨.polynomial 3, [8, 83, 100, 84, 67], ⟨138, true, (217019/1000000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (217019/1000000)⟩, ⟨24, true, (107967/500000)⟩, ⟨15, true, (124499/1000000)⟩, ⟨146, true, (334469/1000000)⟩, ⟨248, true, (333507/1000000)⟩, ⟨237, true, (283279/1000000)⟩, ⟨234, true, (4883/15625)⟩, ⟨14, true, (326849/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨138, true, (217019/1000000)⟩, ⟨24, true, (107967/500000)⟩, ⟨15, true, (124499/1000000)⟩, ⟨146, true, (334469/1000000)⟩, ⟨248, true, (333507/1000000)⟩, ⟨237, true, (283279/1000000)⟩, ⟨234, true, (4883/15625)⟩, ⟨14, true, (326849/1000000)⟩, ⟨37, true, (153623/500000)⟩, ⟨13, true, (338643/1000000)⟩, ⟨34, true, (368913/1000000)⟩, ⟨25, true, (155471/500000)⟩, ⟨35, true, (701233/1000000)⟩, ⟨27, true, (62471/500000)⟩, ⟨127, true, (167103/1000000)⟩, ⟨17, true, (140849/1000000)⟩, ⟨579, true, (117397/1000000)⟩, ⟨56, true, (169777/500000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨179, true, (19061/200000)⟩, ⟨235, true, (48707/125000)⟩, ⟨247, true, (140959/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨258, false, (825232084799/1000000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨14, false, (376409/500000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨25, false, (16530039097/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨245, true, (3499778937/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 25, 27, 30, 39, 46, 51, 52, 53, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 105, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [12, 48, 67, 49, 34], ⟨356, true, (8713/50000)⟩⟩, ⟨.polynomial 5, [13, 56, 64, 21, 38], ⟨357, true, (38359/250000)⟩⟩, ⟨.polynomial 6, [11, 40, 64, 51, 33], ⟨139, true, (123127/1000000)⟩⟩, ⟨.polynomial 9, [60, 70, 6, 73, 59, 12, 39], ⟨126, true, (16921/125000)⟩⟩, ⟨.polynomial 42, [62, 65, 47, 72, 8, 21, 30], ⟨46, true, (167427/1000000)⟩⟩, ⟨.polynomial 10, [14, 61, 53, 6, 72, 62, 35], ⟨16, true, (19129/125000)⟩⟩, ⟨.polynomial 11, [25, 12, 52, 63, 3, 27, 34], ⟨137, true, (6877/62500)⟩⟩, ⟨.polynomial 12, [59, 75, 72, 67, 19, 63, 43], ⟨256, true, (12423/100000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (12423/100000)⟩, ⟨137, true, (6877/62500)⟩, ⟨16, true, (19129/125000)⟩, ⟨46, true, (167427/1000000)⟩, ⟨126, true, (16921/125000)⟩, ⟨139, true, (123127/1000000)⟩, ⟨357, true, (38359/250000)⟩, ⟨356, true, (8713/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [18, 63, 60, 21, 73, 13, 43], ⟨247, true, (14707/100000)⟩⟩, ⟨.polynomial 43, [60, 62, 12, 68, 57, 13, 34], ⟨346, true, (5379/40000)⟩⟩, ⟨.polynomial 15, [66, 10, 63, 61, 14, 58, 39], ⟨468, true, (152391/1000000)⟩⟩, ⟨.polynomial 44, [23, 30, 13, 57, 20, 27, 33], ⟨79, true, (13489/100000)⟩⟩, ⟨.polynomial 19, [79, 7, 2], ⟨34, true, (197451/500000)⟩⟩, ⟨.polynomial 21, [80, 7, 61], ⟨13, true, (42379/125000)⟩⟩, ⟨.polynomial 22, [74, 70, 4], ⟨234, true, (12819/40000)⟩⟩, ⟨.polynomial 23, [75, 7, 14], ⟨235, true, (39149/100000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (39149/100000)⟩, ⟨234, true, (12819/40000)⟩, ⟨13, true, (42379/125000)⟩, ⟨34, true, (197451/500000)⟩, ⟨79, true, (13489/100000)⟩, ⟨468, true, (152391/1000000)⟩, ⟨346, true, (5379/40000)⟩, ⟨247, true, (14707/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [76, 12, 64], ⟨123, true, (40171/125000)⟩⟩, ⟨.polynomial 25, [73, 70, 6], ⟨248, true, (338391/1000000)⟩⟩, ⟨.polynomial 27, [16, 64, 34], ⟨359, true, (363833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 74, 82, 32, 31, 3], ⟨357, true, (76847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 19, 37, 87, 82, 17, 58], ⟨169, true, (104677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 1, 84, 29, 83, 18, 59], ⟨179, true, (48099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 70, 16, 89, 87, 74, 67], ⟨456, true, (36433/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 71, 17, 90, 11, 69, 1], ⟨679, true, (49679/500000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (49679/500000)⟩, ⟨456, true, (36433/250000)⟩, ⟨179, true, (48099/500000)⟩, ⟨169, true, (104677/1000000)⟩, ⟨357, true, (76847/500000)⟩, ⟨359, true, (363833/1000000)⟩, ⟨248, true, (338391/1000000)⟩, ⟨123, true, (40171/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 65, 39, 88, 92, 80, 20], ⟨267, true, (98233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 15, 81, 85, 36, 37, 90], ⟨56, true, (172543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 16, 82, 86, 95, 12, 33], ⟨16, true, (160703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 17, 83, 87, 40, 35, 91], ⟨67, true, (129743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 18, 84, 88, 83, 8, 72], ⟨567, true, (50781/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 68, 43, 84, 14, 81, 80], ⟨347, true, (38381/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 69, 44, 85, 86, 7, 33], ⟨467, true, (32723/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 72, 24, 1, 12, 73, 69], ⟨579, true, (60873/500000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (60873/500000)⟩, ⟨467, true, (32723/250000)⟩, ⟨347, true, (38381/200000)⟩, ⟨567, true, (50781/500000)⟩, ⟨67, true, (129743/1000000)⟩, ⟨16, true, (160703/1000000)⟩, ⟨56, true, (172543/500000)⟩, ⟨267, true, (98233/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨579, true, (60873/500000)⟩, ⟨467, true, (32723/250000)⟩, ⟨347, true, (38381/200000)⟩, ⟨567, true, (50781/500000)⟩, ⟨67, true, (129743/1000000)⟩, ⟨16, true, (160703/1000000)⟩, ⟨56, true, (172543/500000)⟩, ⟨267, true, (98233/1000000)⟩, ⟨679, true, (49679/500000)⟩, ⟨179, true, (48099/500000)⟩, ⟨169, true, (104677/1000000)⟩, ⟨248, true, (338391/1000000)⟩, ⟨123, true, (40171/125000)⟩, ⟨235, true, (39149/100000)⟩, ⟨234, true, (12819/40000)⟩, ⟨13, true, (42379/125000)⟩, ⟨34, true, (197451/500000)⟩, ⟨247, true, (14707/100000)⟩, ⟨146, true, (334469/1000000)⟩, ⟨14, true, (326849/1000000)⟩, ⟨25, true, (155471/500000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨258, false, (825232084799/1000000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨14, false, (376409/500000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨25, false, (16530039097/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨245, true, (3499778937/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 19, 23, 35, 39, 43, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 40, 46, 2, 15, 19, 62], ⟨17, true, (29463/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [24, 41, 47, 3, 13, 58, 55], ⟨127, true, (168321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [25, 42, 48, 4, 50, 20, 12], ⟨167, true, (123057/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [24, 0, 6, 42, 23, 72, 71], ⟨27, true, (32537/250000)⟩⟩, ⟨.polynomial 31, [51, 7], ⟨35, true, (175353/250000)⟩⟩, ⟨.polynomial 32, [1, 68, 60], ⟨25, true, (79037/250000)⟩⟩, ⟨.polynomial 34, [73, 11, 54], ⟨13, true, (346703/1000000)⟩⟩, ⟨.polynomial 35, [74, 11, 54], ⟨37, true, (315743/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (315743/1000000)⟩, ⟨13, true, (346703/1000000)⟩, ⟨25, true, (79037/250000)⟩, ⟨35, true, (175353/250000)⟩, ⟨27, true, (32537/250000)⟩, ⟨167, true, (123057/1000000)⟩, ⟨127, true, (168321/1000000)⟩, ⟨17, true, (29463/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [72, 7, 49], ⟨14, true, (66663/200000)⟩⟩, ⟨.polynomial 38, [69, 16, 56], ⟨237, true, (284233/1000000)⟩⟩, ⟨.polynomial 40, [51, 11, 7], ⟨146, true, (346949/1000000)⟩⟩, ⟨.polynomial 45, [14, 11, 19], ⟨569, true, (161333/500000)⟩⟩, ⟨.polynomial 46, [7, 62, 78, 64, 48], ⟨358, true, (3019/25000)⟩⟩, ⟨.polynomial 4, [8, 61, 80, 62, 47], ⟨356, true, (34857/200000)⟩⟩, ⟨.polynomial 47, [7, 1, 80, 63, 49], ⟨138, true, (109009/500000)⟩⟩, ⟨.polynomial 5, [10, 70, 78, 28, 52], ⟨357, true, (153719/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (153719/1000000)⟩, ⟨138, true, (109009/500000)⟩, ⟨356, true, (34857/200000)⟩, ⟨358, true, (3019/25000)⟩, ⟨569, true, (161333/500000)⟩, ⟨146, true, (346949/1000000)⟩, ⟨237, true, (284233/1000000)⟩, ⟨14, true, (66663/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [9, 54, 78, 65, 47], ⟨139, true, (15533/125000)⟩⟩, ⟨.polynomial 9, [74, 84, 6, 87, 73, 10, 53], ⟨126, true, (137679/1000000)⟩⟩, ⟨.polynomial 42, [76, 79, 61, 86, 29, 24, 44], ⟨46, true, (34341/200000)⟩⟩, ⟨.polynomial 11, [28, 33, 65, 76, 2, 36, 47], ⟨137, true, (112273/1000000)⟩⟩, ⟨.polynomial 12, [72, 88, 85, 80, 15, 76, 56], ⟨256, true, (497/4000)⟩⟩, ⟨.polynomial 13, [37, 76, 73, 17, 86, 11, 56], ⟨247, true, (15087/100000)⟩⟩, ⟨.polynomial 43, [73, 75, 11, 81, 70, 33, 47], ⟨346, true, (136423/1000000)⟩⟩, ⟨.polynomial 15, [79, 8, 76, 74, 34, 71, 52], ⟨468, true, (153221/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (153221/1000000)⟩, ⟨346, true, (136423/1000000)⟩, ⟨247, true, (15087/100000)⟩, ⟨256, true, (497/4000)⟩, ⟨137, true, (112273/1000000)⟩, ⟨46, true, (34341/200000)⟩, ⟨126, true, (137679/1000000)⟩, ⟨139, true, (15533/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [91, 5, 1], ⟨34, true, (50141/125000)⟩⟩, ⟨.polynomial 20, [60, 92, 11], ⟨56, false, (24349/40000)⟩⟩, ⟨.polynomial 22, [86, 82, 3], ⟨234, true, (322423/1000000)⟩⟩, ⟨.polynomial 23, [87, 6, 13], ⟨235, true, (78307/200000)⟩⟩, ⟨.polynomial 24, [88, 10, 76], ⟨123, true, (323679/1000000)⟩⟩, ⟨.polynomial 25, [85, 82, 5], ⟨248, true, (339221/1000000)⟩⟩, ⟨.polynomial 27, [14, 76, 30], ⟨359, true, (73693/200000)⟩⟩, ⟨.polynomial 28, [19, 5], ⟨59, true, (130667/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (130667/1000000)⟩, ⟨359, true, (73693/200000)⟩, ⟨248, true, (339221/1000000)⟩, ⟨123, true, (323679/1000000)⟩, ⟨235, true, (78307/200000)⟩, ⟨234, true, (322423/1000000)⟩, ⟨56, false, (24349/40000)⟩, ⟨34, true, (50141/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨59, true, (130667/1000000)⟩, ⟨359, true, (73693/200000)⟩, ⟨248, true, (339221/1000000)⟩, ⟨123, true, (323679/1000000)⟩, ⟨235, true, (78307/200000)⟩, ⟨234, true, (322423/1000000)⟩, ⟨34, true, (50141/125000)⟩, ⟨346, true, (136423/1000000)⟩, ⟨247, true, (15087/100000)⟩, ⟨137, true, (112273/1000000)⟩, ⟨126, true, (137679/1000000)⟩, ⟨139, true, (15533/125000)⟩, ⟨356, true, (34857/200000)⟩, ⟨146, true, (346949/1000000)⟩, ⟨14, true, (66663/200000)⟩, ⟨37, true, (315743/1000000)⟩, ⟨13, true, (346703/1000000)⟩, ⟨25, true, (79037/250000)⟩, ⟨35, true, (175353/250000)⟩, ⟨27, true, (32537/250000)⟩, ⟨127, true, (168321/1000000)⟩, ⟨17, true, (29463/200000)⟩, ⟨16, true, (160703/1000000)⟩, ⟨56, true, (172543/500000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨14, false, (376409/500000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨25, false, (16530039097/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 18, 21, 23, 24, 25, 26, 27, 28, 30, 31, 37, 38, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [39, 56, 63, 19, 18, 4], ⟨357, true, (76863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 13, 24, 68, 63, 12, 41], ⟨169, true, (21063/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [39, 1, 65, 17, 64, 13, 42], ⟨179, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [39, 52, 25, 70, 68, 56, 49], ⟨456, true, (72867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 47, 25, 68, 72, 61, 14], ⟨267, true, (98519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 12, 62, 65, 22, 23, 70], ⟨56, true, (346283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 13, 63, 66, 75, 22, 20], ⟨16, true, (81349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 14, 64, 67, 26, 22, 71], ⟨67, true, (132113/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (132113/1000000)⟩, ⟨16, true, (81349/500000)⟩, ⟨56, true, (346283/1000000)⟩, ⟨267, true, (98519/1000000)⟩, ⟨456, true, (72867/500000)⟩, ⟨179, true, (96319/1000000)⟩, ⟨169, true, (21063/200000)⟩, ⟨357, true, (76863/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 15, 65, 68, 64, 7, 53], ⟨567, true, (101567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 50, 29, 65, 14, 62, 61], ⟨347, true, (1537/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 51, 30, 66, 67, 6, 23], ⟨467, true, (132377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 54, 20, 1, 12, 55, 51], ⟨579, true, (61119/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 54, 59, 2, 28, 26, 74], ⟨17, true, (29783/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 55, 60, 3, 16, 71, 68], ⟨127, true, (168583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 56, 61, 4, 63, 27, 12], ⟨167, true, (62311/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [39, 0, 6, 56, 32, 84, 83], ⟨27, true, (411/3125)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (411/3125)⟩, ⟨167, true, (62311/500000)⟩, ⟨127, true, (168583/1000000)⟩, ⟨17, true, (29783/200000)⟩, ⟨579, true, (61119/500000)⟩, ⟨467, true, (132377/1000000)⟩, ⟨347, true, (1537/8000)⟩, ⟨567, true, (101567/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [64, 7], ⟨35, true, (701417/1000000)⟩⟩, ⟨.polynomial 32, [1, 80, 73], ⟨25, true, (3969/12500)⟩⟩, ⟨.polynomial 34, [85, 11, 67], ⟨13, true, (174349/500000)⟩⟩, ⟨.polynomial 35, [86, 11, 67], ⟨37, true, (318113/1000000)⟩⟩, ⟨.polynomial 36, [84, 7, 63], ⟨14, true, (66983/200000)⟩⟩, ⟨.polynomial 38, [81, 16, 69], ⟨237, true, (284519/1000000)⟩⟩, ⟨.polynomial 40, [65, 11, 7], ⟨146, true, (349999/1000000)⟩⟩, ⟨.polynomial 41, [6, 85, 4, 23, 58], ⟨15, true, (13343/100000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (13343/100000)⟩, ⟨146, true, (349999/1000000)⟩, ⟨237, true, (284519/1000000)⟩, ⟨14, true, (66983/200000)⟩, ⟨37, true, (318113/1000000)⟩, ⟨13, true, (174349/500000)⟩, ⟨25, true, (3969/12500)⟩, ⟨35, true, (701417/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [7, 75, 90, 77, 62], ⟨358, true, (120761/1000000)⟩⟩, ⟨.polynomial 4, [8, 74, 92, 75, 61], ⟨356, true, (87143/500000)⟩⟩, ⟨.polynomial 47, [7, 1, 92, 76, 63], ⟨138, true, (218293/1000000)⟩⟩, ⟨.polynomial 5, [10, 83, 90, 31, 66], ⟨357, true, (153727/1000000)⟩⟩, ⟨.polynomial 6, [9, 68, 90, 78, 61], ⟨139, true, (24909/200000)⟩⟩, ⟨.polynomial 9, [87, 96, 6, 99, 86, 10, 67], ⟨126, true, (69123/500000)⟩⟩, ⟨.polynomial 11, [27, 35, 77, 88, 1, 38, 60], ⟨137, true, (113119/1000000)⟩⟩, ⟨.polynomial 13, [37, 87, 84, 15, 96, 9, 68], ⟨247, true, (18977/125000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (18977/125000)⟩, ⟨137, true, (113119/1000000)⟩, ⟨126, true, (69123/500000)⟩, ⟨139, true, (24909/200000)⟩, ⟨357, true, (153727/1000000)⟩, ⟨138, true, (218293/1000000)⟩, ⟨356, true, (87143/500000)⟩, ⟨358, true, (120761/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨247, true, (18977/125000)⟩, ⟨137, true, (113119/1000000)⟩, ⟨126, true, (69123/500000)⟩, ⟨139, true, (24909/200000)⟩, ⟨357, true, (153727/1000000)⟩, ⟨138, true, (218293/1000000)⟩, ⟨356, true, (87143/500000)⟩, ⟨358, true, (120761/1000000)⟩, ⟨15, true, (13343/100000)⟩, ⟨146, true, (349999/1000000)⟩, ⟨14, true, (66983/200000)⟩, ⟨37, true, (318113/1000000)⟩, ⟨13, true, (174349/500000)⟩, ⟨25, true, (3969/12500)⟩, ⟨35, true, (701417/1000000)⟩, ⟨27, true, (411/3125)⟩, ⟨127, true, (168583/1000000)⟩, ⟨579, true, (61119/500000)⟩, ⟨567, true, (101567/1000000)⟩, ⟨16, true, (81349/500000)⟩, ⟨56, true, (346283/1000000)⟩, ⟨456, true, (72867/500000)⟩, ⟨179, true, (96319/1000000)⟩, ⟨248, true, (339221/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 23, 25, 26, 28, 29, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [49, 51, 9, 56, 46, 23, 28], ⟨346, true, (136859/1000000)⟩⟩, ⟨.polynomial 15, [55, 6, 52, 50, 24, 47, 32], ⟨468, true, (4793/31250)⟩⟩, ⟨.polynomial 44, [16, 24, 10, 46, 14, 19, 27], ⟨79, true, (17493/125000)⟩⟩, ⟨.polynomial 20, [39, 67, 9], ⟨56, false, (152181/250000)⟩⟩, ⟨.polynomial 22, [61, 58, 3], ⟨234, true, (322859/1000000)⟩⟩, ⟨.polynomial 24, [62, 7, 51], ⟨123, true, (162123/500000)⟩⟩, ⟨.polynomial 25, [60, 57, 4], ⟨248, true, (21211/62500)⟩⟩, ⟨.polynomial 27, [11, 51, 24], ⟨359, true, (73793/200000)⟩⟩]
def state20 : List Endpoint := [⟨359, true, (73793/200000)⟩, ⟨248, true, (21211/62500)⟩, ⟨123, true, (162123/500000)⟩, ⟨234, true, (322859/1000000)⟩, ⟨56, false, (152181/250000)⟩, ⟨79, true, (17493/125000)⟩, ⟨468, true, (4793/31250)⟩, ⟨346, true, (136859/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 14, 28, 72, 67, 11, 46], ⟨169, true, (105469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [45, 13, 69, 20, 68, 12, 47], ⟨179, true, (24087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [45, 56, 29, 74, 7, 54, 0], ⟨679, true, (25023/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 10, 65, 68, 24, 25, 73], ⟨56, true, (346593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 11, 66, 69, 78, 24, 22], ⟨16, true, (32641/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 12, 67, 70, 28, 24, 74], ⟨67, true, (132757/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 53, 30, 67, 9, 64, 63], ⟨347, true, (96087/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 54, 31, 68, 69, 36, 24], ⟨467, true, (66369/500000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (66369/500000)⟩, ⟨347, true, (96087/500000)⟩, ⟨67, true, (132757/1000000)⟩, ⟨16, true, (32641/200000)⟩, ⟨56, true, (346593/1000000)⟩, ⟨679, true, (25023/250000)⟩, ⟨179, true, (24087/250000)⟩, ⟨169, true, (105469/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 57, 17, 1, 8, 58, 54], ⟨579, true, (122291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 57, 61, 2, 29, 27, 76], ⟨17, true, (74661/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 58, 62, 3, 12, 73, 70], ⟨127, true, (168647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 59, 63, 4, 65, 28, 10], ⟨167, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [44, 0, 38, 59, 33, 86, 85], ⟨27, true, (211/1600)⟩⟩, ⟨.polynomial 32, [0, 81, 74], ⟨25, true, (2543/8000)⟩⟩, ⟨.polynomial 34, [86, 9, 68], ⟨13, true, (69841/200000)⟩⟩, ⟨.polynomial 35, [87, 9, 68], ⟨37, true, (318757/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (318757/1000000)⟩, ⟨13, true, (69841/200000)⟩, ⟨25, true, (2543/8000)⟩, ⟨27, true, (211/1600)⟩, ⟨167, true, (31251/250000)⟩, ⟨127, true, (168647/1000000)⟩, ⟨17, true, (74661/500000)⟩, ⟨579, true, (122291/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [85, 6, 65], ⟨14, true, (167661/500000)⟩⟩, ⟨.polynomial 48, [29, 69, 8], ⟨359, true, (184509/500000)⟩⟩, ⟨.polynomial 40, [67, 10, 6], ⟨146, true, (175371/500000)⟩⟩, ⟨.polynomial 45, [45, 10, 16], ⟨569, true, (6479/20000)⟩⟩, ⟨.polynomial 47, [5, 35, 91, 75, 64], ⟨138, true, (218363/1000000)⟩⟩, ⟨.polynomial 6, [6, 67, 88, 76, 62], ⟨139, true, (124617/1000000)⟩⟩, ⟨.polynomial 9, [85, 94, 3, 97, 84, 7, 67], ⟨126, true, (138387/1000000)⟩⟩, ⟨.polynomial 11, [21, 26, 75, 86, 1, 31, 61], ⟨137, true, (28331/250000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (28331/250000)⟩, ⟨126, true, (138387/1000000)⟩, ⟨139, true, (124617/1000000)⟩, ⟨138, true, (218363/1000000)⟩, ⟨569, true, (6479/20000)⟩, ⟨146, true, (175371/500000)⟩, ⟨359, true, (184509/500000)⟩, ⟨14, true, (167661/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨137, true, (28331/250000)⟩, ⟨126, true, (138387/1000000)⟩, ⟨139, true, (124617/1000000)⟩, ⟨138, true, (218363/1000000)⟩, ⟨569, true, (6479/20000)⟩, ⟨146, true, (175371/500000)⟩, ⟨359, true, (184509/500000)⟩, ⟨14, true, (167661/500000)⟩, ⟨37, true, (318757/1000000)⟩, ⟨13, true, (69841/200000)⟩, ⟨25, true, (2543/8000)⟩, ⟨27, true, (211/1600)⟩, ⟨127, true, (168647/1000000)⟩, ⟨16, true, (32641/200000)⟩, ⟨56, true, (346593/1000000)⟩, ⟨248, true, (21211/62500)⟩, ⟨56, false, (152181/250000)⟩, ⟨357, true, (153727/1000000)⟩, ⟨356, true, (87143/500000)⟩, ⟨358, true, (120761/1000000)⟩, ⟨35, true, (701417/1000000)⟩, ⟨567, true, (101567/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (123802507107/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 19, 20, 25, 28, 36, 38, 39, 46, 50, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [46, 48, 5, 53, 43, 15, 26], ⟨346, true, (428/3125)⟩⟩, ⟨.polynomial 15, [52, 4, 49, 47, 16, 44, 29], ⟨468, true, (2397/15625)⟩⟩, ⟨.polynomial 22, [56, 53, 1], ⟨234, true, (4037/12500)⟩⟩, ⟨.polynomial 24, [57, 4, 46], ⟨123, true, (324387/1000000)⟩⟩, ⟨.polynomial 25, [55, 52, 2], ⟨248, true, (21213/62500)⟩⟩, ⟨.polynomial 28, [9, 21], ⟨59, true, (131187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [39, 24, 20, 67, 62, 8, 41], ⟨169, true, (105509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 24, 64, 15, 63, 9, 42], ⟨179, true, (24089/250000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (24089/250000)⟩, ⟨169, true, (105509/1000000)⟩, ⟨59, true, (131187/1000000)⟩, ⟨248, true, (21213/62500)⟩, ⟨123, true, (324387/1000000)⟩, ⟨234, true, (4037/12500)⟩, ⟨468, true, (2397/15625)⟩, ⟨346, true, (428/3125)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 51, 21, 69, 67, 55, 48], ⟨456, true, (29147/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 8, 60, 63, 19, 29, 68], ⟨56, true, (346673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 9, 61, 64, 73, 19, 17], ⟨16, true, (81667/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 10, 62, 65, 22, 19, 69], ⟨67, true, (132927/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 48, 24, 62, 9, 59, 58], ⟨347, true, (38437/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 49, 25, 63, 64, 4, 18], ⟨467, true, (66413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 52, 14, 1, 20, 53, 49], ⟨579, true, (122297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 52, 56, 2, 24, 22, 71], ⟨17, true, (5977/40000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (5977/40000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨467, true, (66413/500000)⟩, ⟨347, true, (38437/200000)⟩, ⟨67, true, (132927/1000000)⟩, ⟨16, true, (81667/500000)⟩, ⟨56, true, (346673/1000000)⟩, ⟨456, true, (29147/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 53, 57, 3, 12, 68, 65], ⟨127, true, (168663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 54, 58, 4, 60, 22, 10], ⟨167, true, (62549/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [40, 0, 39, 54, 28, 81, 80], ⟨27, true, (65983/500000)⟩⟩, ⟨.polynomial 32, [0, 76, 69], ⟨25, true, (158983/500000)⟩⟩, ⟨.polynomial 34, [81, 9, 63], ⟨13, true, (174667/500000)⟩⟩, ⟨.polynomial 35, [82, 9, 63], ⟨37, true, (318927/1000000)⟩⟩, ⟨.polynomial 36, [80, 6, 60], ⟨14, true, (13417/40000)⟩⟩, ⟨.polynomial 40, [61, 9, 5], ⟨146, true, (87731/250000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (87731/250000)⟩, ⟨14, true, (13417/40000)⟩, ⟨37, true, (318927/1000000)⟩, ⟨13, true, (174667/500000)⟩, ⟨25, true, (158983/500000)⟩, ⟨27, true, (65983/500000)⟩, ⟨167, true, (62549/500000)⟩, ⟨127, true, (168663/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [44, 80, 3, 18, 55], ⟨15, true, (33437/250000)⟩⟩, ⟨.polynomial 47, [4, 44, 85, 69, 58], ⟨138, true, (218381/1000000)⟩⟩, ⟨.polynomial 6, [5, 61, 82, 70, 56], ⟨139, true, (24927/200000)⟩⟩, ⟨.polynomial 9, [79, 88, 3, 91, 78, 6, 61], ⟨126, true, (69211/500000)⟩⟩, ⟨.polynomial 43, [74, 76, 4, 81, 71, 23, 54], ⟨346, true, (17123/125000)⟩⟩, ⟨.polynomial 15, [80, 3, 77, 75, 24, 72, 57], ⟨468, true, (30683/200000)⟩⟩, ⟨.polynomial 44, [50, 22, 5, 71, 9, 15, 53], ⟨79, true, (3503/25000)⟩⟩, ⟨.polynomial 22, [85, 82, 2], ⟨234, true, (40373/125000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (40373/125000)⟩, ⟨79, true, (3503/25000)⟩, ⟨468, true, (30683/200000)⟩, ⟨346, true, (17123/125000)⟩, ⟨126, true, (69211/500000)⟩, ⟨139, true, (24927/200000)⟩, ⟨138, true, (218381/1000000)⟩, ⟨15, true, (33437/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨234, true, (40373/125000)⟩, ⟨79, true, (3503/25000)⟩, ⟨468, true, (30683/200000)⟩, ⟨346, true, (17123/125000)⟩, ⟨126, true, (69211/500000)⟩, ⟨139, true, (24927/200000)⟩, ⟨146, true, (87731/250000)⟩, ⟨14, true, (13417/40000)⟩, ⟨37, true, (318927/1000000)⟩, ⟨13, true, (174667/500000)⟩, ⟨25, true, (158983/500000)⟩, ⟨27, true, (65983/500000)⟩, ⟨127, true, (168663/1000000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨16, true, (81667/500000)⟩, ⟨56, true, (346673/1000000)⟩, ⟨456, true, (29147/200000)⟩, ⟨56, false, (152181/250000)⟩, ⟨357, true, (153727/1000000)⟩, ⟨356, true, (87143/500000)⟩, ⟨358, true, (120761/1000000)⟩, ⟨35, true, (701417/1000000)⟩, ⟨567, true, (101567/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨123, false, (4121751527/6250000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 17, 21, 22, 23, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [53, 4, 42], ⟨123, true, (162211/500000)⟩⟩, ⟨.polynomial 25, [51, 48, 3], ⟨248, true, (67883/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 21, 17, 62, 57, 7, 38], ⟨169, true, (105519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 21, 59, 11, 58, 8, 39], ⟨179, true, (48179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [37, 46, 18, 64, 5, 44, 0], ⟨679, true, (50059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 8, 55, 58, 15, 26, 63], ⟨56, true, (346693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 9, 56, 59, 68, 15, 13], ⟨16, true, (163367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 10, 57, 60, 18, 15, 64], ⟨67, true, (33243/250000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (33243/250000)⟩, ⟨16, true, (163367/1000000)⟩, ⟨56, true, (346693/1000000)⟩, ⟨679, true, (50059/500000)⟩, ⟨179, true, (48179/500000)⟩, ⟨169, true, (105519/1000000)⟩, ⟨248, true, (67883/200000)⟩, ⟨123, true, (162211/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 45, 20, 57, 8, 54, 53], ⟨347, true, (48047/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [37, 46, 21, 58, 59, 25, 15], ⟨467, true, (132847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 48, 50, 1, 19, 17, 65], ⟨17, true, (149451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 49, 51, 2, 10, 62, 59], ⟨127, true, (168667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 50, 52, 3, 54, 18, 9], ⟨167, true, (125121/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [36, 0, 35, 50, 23, 75, 74], ⟨27, true, (131989/1000000)⟩⟩, ⟨.polynomial 32, [0, 70, 63], ⟨25, true, (317989/1000000)⟩⟩, ⟨.polynomial 34, [75, 8, 57], ⟨13, true, (349367/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (349367/1000000)⟩, ⟨25, true, (317989/1000000)⟩, ⟨27, true, (131989/1000000)⟩, ⟨167, true, (125121/1000000)⟩, ⟨127, true, (168667/1000000)⟩, ⟨17, true, (149451/1000000)⟩, ⟨467, true, (132847/1000000)⟩, ⟨347, true, (48047/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [76, 8, 57], ⟨37, true, (79743/250000)⟩⟩, ⟨.polynomial 36, [74, 6, 56], ⟨14, true, (335451/1000000)⟩⟩, ⟨.polynomial 40, [57, 8, 5], ⟨146, true, (43871/125000)⟩⟩, ⟨.polynomial 45, [41, 32, 14], ⟨569, true, (161991/500000)⟩⟩, ⟨.polynomial 47, [4, 40, 79, 63, 54], ⟨138, true, (43677/200000)⟩⟩, ⟨.polynomial 6, [5, 57, 76, 64, 52], ⟨139, true, (779/6250)⟩⟩, ⟨.polynomial 43, [67, 69, 3, 74, 64, 20, 49], ⟨346, true, (13699/100000)⟩⟩, ⟨.polynomial 15, [73, 2, 70, 68, 21, 65, 52], ⟨468, true, (153417/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (153417/1000000)⟩, ⟨346, true, (13699/100000)⟩, ⟨139, true, (779/6250)⟩, ⟨138, true, (43677/200000)⟩, ⟨569, true, (161991/500000)⟩, ⟨146, true, (43871/125000)⟩, ⟨14, true, (335451/1000000)⟩, ⟨37, true, (79743/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 22, [77, 74, 1], ⟨234, true, (32299/100000)⟩⟩, ⟨.polynomial 25, [75, 72, 1], ⟨248, true, (339417/1000000)⟩⟩, ⟨.polynomial 28, [6, 43], ⟨59, true, (82/625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 46, 21, 87, 82, 5, 63], ⟨169, true, (105521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 46, 84, 11, 83, 6, 64], ⟨179, true, (96359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 6, 79, 82, 14, 50, 87], ⟨56, true, (346699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 7, 80, 83, 92, 14, 12], ⟨16, true, (1307/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 8, 81, 84, 17, 14, 88], ⟨67, true, (132983/1000000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (132983/1000000)⟩, ⟨16, true, (1307/8000)⟩, ⟨56, true, (346699/1000000)⟩, ⟨179, true, (96359/1000000)⟩, ⟨169, true, (105521/1000000)⟩, ⟨59, true, (82/625)⟩, ⟨248, true, (339417/1000000)⟩, ⟨234, true, (32299/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨67, true, (132983/1000000)⟩, ⟨16, true, (1307/8000)⟩, ⟨56, true, (346699/1000000)⟩, ⟨179, true, (96359/1000000)⟩, ⟨169, true, (105521/1000000)⟩, ⟨59, true, (82/625)⟩, ⟨248, true, (339417/1000000)⟩, ⟨234, true, (32299/100000)⟩, ⟨146, true, (43871/125000)⟩, ⟨14, true, (335451/1000000)⟩, ⟨13, true, (349367/1000000)⟩, ⟨25, true, (317989/1000000)⟩, ⟨127, true, (168667/1000000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨456, true, (29147/200000)⟩, ⟨356, true, (87143/500000)⟩, ⟨35, true, (701417/1000000)⟩, ⟨567, true, (101567/1000000)⟩, ⟨156, false, (721939/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨349, false, (10270817851/12500000000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨128, false, (16571403091/20000000000)⟩, ⟨125, false, (165035033567/200000000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨15, false, (32973804809/50000000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨35, false, (87601/100000)⟩, ⟨34, false, (41331499529/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106894736599/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53011/100000)⟩, ⟨345, true, (12399/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 16, 17, 20, 45, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [23, 31, 12, 42, 7, 40, 39], ⟨347, true, (192189/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [24, 32, 13, 43, 44, 15, 9], ⟨467, true, (33213/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [22, 34, 36, 1, 12, 11, 50], ⟨17, true, (74729/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [23, 35, 37, 2, 39, 11, 7], ⟨167, true, (62563/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [22, 0, 21, 35, 15, 58, 57], ⟨27, true, (65997/500000)⟩⟩, ⟨.polynomial 32, [0, 54, 47], ⟨25, true, (158997/500000)⟩⟩, ⟨.polynomial 34, [58, 7, 42], ⟨13, true, (559/1600)⟩⟩, ⟨.polynomial 35, [59, 7, 42], ⟨37, true, (318983/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (318983/1000000)⟩, ⟨13, true, (559/1600)⟩, ⟨25, true, (158997/500000)⟩, ⟨27, true, (65997/500000)⟩, ⟨167, true, (62563/500000)⟩, ⟨17, true, (74729/500000)⟩, ⟨467, true, (33213/250000)⟩, ⟨347, true, (192189/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [58, 5, 41], ⟨14, true, (167729/500000)⟩⟩, ⟨.polynomial 40, [42, 7, 5], ⟨146, true, (175489/500000)⟩⟩, ⟨.polynomial 6, [3, 40, 58, 47, 35], ⟨139, true, (124641/1000000)⟩⟩, ⟨.polynomial 9, [55, 63, 1, 66, 54, 4, 40], ⟨126, true, (138433/1000000)⟩⟩, ⟨.polynomial 43, [51, 53, 2, 57, 48, 18, 34], ⟨346, true, (136991/1000000)⟩⟩, ⟨.polynomial 22, [59, 56, 0], ⟨234, true, (322991/1000000)⟩⟩, ⟨.polynomial 24, [60, 2, 50], ⟨123, true, (324433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 30, 17, 67, 63, 4, 45], ⟨169, true, (52761/500000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (52761/500000)⟩, ⟨123, true, (324433/1000000)⟩, ⟨234, true, (322991/1000000)⟩, ⟨346, true, (136991/1000000)⟩, ⟨126, true, (138433/1000000)⟩, ⟨139, true, (124641/1000000)⟩, ⟨146, true, (175489/500000)⟩, ⟨14, true, (167729/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [40, 3, 59, 62, 70, 9, 7], ⟨16, true, (163377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 4, 60, 63, 12, 9, 67], ⟨67, true, (66493/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 50, 52, 17, 11, 9, 66], ⟨17, true, (7473/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 51, 53, 18, 55, 9, 3], ⟨167, true, (15641/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [38, 0, 37, 51, 14, 74, 73], ⟨27, true, (32999/250000)⟩⟩, ⟨.polynomial 34, [73, 4, 57], ⟨13, true, (349377/1000000)⟩⟩, ⟨.polynomial 35, [74, 4, 57], ⟨37, true, (159493/500000)⟩⟩, ⟨.polynomial 36, [73, 4, 56], ⟨14, true, (16773/50000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (16773/50000)⟩, ⟨37, true, (159493/500000)⟩, ⟨13, true, (349377/1000000)⟩, ⟨27, true, (32999/250000)⟩, ⟨167, true, (15641/125000)⟩, ⟨17, true, (7473/50000)⟩, ⟨67, true, (66493/500000)⟩, ⟨16, true, (163377/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨14, true, (16773/50000)⟩, ⟨37, true, (159493/500000)⟩, ⟨13, true, (349377/1000000)⟩, ⟨27, true, (32999/250000)⟩, ⟨16, true, (163377/1000000)⟩, ⟨123, true, (324433/1000000)⟩, ⟨234, true, (322991/1000000)⟩, ⟨346, true, (136991/1000000)⟩, ⟨179, true, (96359/1000000)⟩, ⟨59, true, (82/625)⟩, ⟨248, true, (339417/1000000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨35, true, (701417/1000000)⟩, ⟨567, true, (101567/1000000)⟩, ⟨135, false, (87601/100000)⟩, ⟨134, false, (438091675169/500000000000)⟩, ⟨234, false, (411987503/625000000)⟩, ⟨39, false, (830360799013/1000000000000)⟩, ⟨13, false, (32973804809/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53011/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 7, 9, 10, 11, 27, 29, 30, 37, 40, 41, 43, 45, 48, 50, 51, 54, 56, 57, 58, 59, 60, 62, 66, 67, 68, 70, 71, 72, 74, 75, 76, 78] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [12, 31, 2, 9, 17], ⟨15, true, (133761/1000000)⟩⟩, ⟨.polynomial 44, [13, 9, 0, 23, 3, 12, 15], ⟨79, true, (14013/100000)⟩⟩, ⟨.polynomial 49, [8, 10, 30, 24, 7, 22, 17], ⟨279, true, (7889/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [21, 27, 7, 37, 1, 25, 11], ⟨679, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [20, 11, 31, 33, 39, 6, 4], ⟨16, true, (81689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [21, 12, 32, 34, 8, 6, 37], ⟨67, true, (132987/1000000)⟩⟩, ⟨.polynomial 34, [40, 1, 30], ⟨13, true, (174689/500000)⟩⟩, ⟨.polynomial 35, [41, 1, 30], ⟨37, true, (318987/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (318987/1000000)⟩, ⟨13, true, (174689/500000)⟩, ⟨67, true, (132987/1000000)⟩, ⟨16, true, (81689/500000)⟩, ⟨679, true, (2503/25000)⟩, ⟨279, true, (7889/62500)⟩, ⟨79, true, (14013/100000)⟩, ⟨15, true, (133761/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [21, 19, 4], ⟨569, true, (20249/62500)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (20249/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-174689/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-339417/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-20249/62500),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-7889/62500),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-318987/1000000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation20
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (174689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((174689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (339417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((339417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (20249/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((20249/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨279, true, (7889/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((7889/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (318987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((318987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation20.terms (by simpa [CoordinateRelation20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((123601/1000000),(59691/125000)), ((12353/100000),(464521/1000000)), ((565583/1000000),(13686/15625)), ((106037/200000),(13686/15625)), ((106037/200000),(13686/15625)), ((106037/200000),(876399/1000000)), ((176687/500000),(646257/1000000)), ((123601/1000000),(97931/250000)), ((124877/500000),(346881/500000)), ((194937/500000),(783287/1000000)), ((22953/31250),1), ((126501/1000000),(244331/500000)), ((12353/100000),(1582/3125)), ((702617/1000000),1)]

def box0 : Box := [((123591/1000000),(477581/1000000)), ((12353/100000),(92939/200000)), ((282769/500000),(17519/20000)), ((53011/100000),(87601/100000)), ((530093/1000000),(87601/100000)), ((53011/100000),(876409/1000000)), ((353329/1000000),(129273/200000)), ((123601/1000000),(98029/250000)), ((124807/500000),(346977/500000)), ((389727/1000000),(783341/1000000)), ((367173/500000),1), ((126313/1000000),(122189/250000)), ((12353/100000),(253167/500000)), ((351267/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(126313/1000000)⟩, ⟨1,0,false,(477581/1000000)⟩, ⟨2,11,false,(122189/250000)⟩, ⟨3,2,false,(17519/20000)⟩, ⟨3,10,true,(367173/500000)⟩, ⟨4,13,true,(351267/500000)⟩, ⟨5,7,true,(123601/1000000)⟩, ⟨6,12,false,(253167/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123591/1000000),(477581/1000000)), ((12353/100000),(464593/1000000)), ((282769/500000),(17519/20000)), ((53011/100000),(87601/100000)), ((530093/1000000),(87601/100000)), ((53011/100000),(876409/1000000)), ((353359/1000000),(646299/1000000)), ((123601/1000000),(97951/250000)), ((124877/500000),(693861/1000000)), ((97463/250000),(78331/100000)), ((367173/500000),1), ((126313/1000000),(122189/250000)), ((12353/100000),(253167/500000)), ((351267/500000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(646299/1000000)⟩, ⟨8,8,true,(124877/500000)⟩, ⟨9,9,false,(78331/100000)⟩, ⟨10,7,false,(97951/250000)⟩, ⟨11,1,false,(464593/1000000)⟩, ⟨11,6,true,(353359/1000000)⟩, ⟨12,8,false,(693861/1000000)⟩, ⟨13,9,true,(97463/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123601/1000000),(477581/1000000)), ((12353/100000),(464593/1000000)), ((8837/15625),(17519/20000)), ((530159/1000000),(17519/20000)), ((53011/100000),(17519/20000)), ((530159/1000000),(876399/1000000)), ((353359/1000000),(646299/1000000)), ((123601/1000000),(97951/250000)), ((124877/500000),(693861/1000000)), ((97463/250000),(78331/100000)), ((367173/500000),1), ((126313/1000000),(122189/250000)), ((12353/100000),(253167/500000)), ((351267/500000),1)]
def cutGroup2 : List Cut := [⟨14,4,false,(17519/20000)⟩, ⟨15,0,true,(123601/1000000)⟩, ⟨16,5,false,(876399/1000000)⟩, ⟨17,2,true,(8837/15625)⟩, ⟨18,3,false,(17519/20000)⟩, ⟨18,4,true,(53011/100000)⟩, ⟨19,3,true,(530159/1000000)⟩, ⟨20,5,true,(530159/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123601/1000000),(477543/1000000)), ((12353/100000),(464593/1000000)), ((8837/15625),(218979/250000)), ((530159/1000000),(17519/20000)), ((53011/100000),(17519/20000)), ((530159/1000000),(876399/1000000)), ((353359/1000000),(161567/250000)), ((123601/1000000),(97951/250000)), ((124877/500000),(693861/1000000)), ((97463/250000),(78331/100000)), ((367229/500000),1), ((126463/1000000),(61087/125000)), ((12353/100000),(253137/500000)), ((175647/250000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(126463/1000000)⟩, ⟨1,0,false,(477543/1000000)⟩, ⟨2,11,false,(61087/125000)⟩, ⟨3,2,false,(218979/250000)⟩, ⟨3,10,true,(367229/500000)⟩, ⟨4,13,true,(175647/250000)⟩, ⟨6,12,false,(253137/500000)⟩, ⟨7,6,false,(161567/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123601/1000000),(477543/1000000)), ((12353/100000),(232271/500000)), ((565583/1000000),(218979/250000)), ((530159/1000000),(17519/20000)), ((53011/100000),(218979/250000)), ((530159/1000000),(876399/1000000)), ((176687/500000),(161567/250000)), ((123601/1000000),(391751/1000000)), ((124877/500000),(693793/1000000)), ((194937/500000),(783287/1000000)), ((367229/500000),1), ((126463/1000000),(61087/125000)), ((12353/100000),(253137/500000)), ((175647/250000),1)]
def cutGroup4 : List Cut := [⟨9,9,false,(783287/1000000)⟩, ⟨10,7,false,(391751/1000000)⟩, ⟨11,1,false,(232271/500000)⟩, ⟨11,6,true,(176687/500000)⟩, ⟨12,8,false,(693793/1000000)⟩, ⟨13,9,true,(194937/500000)⟩, ⟨14,4,false,(218979/250000)⟩, ⟨17,2,true,(565583/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123601/1000000),(59691/125000)), ((12353/100000),(232271/500000)), ((565583/1000000),(13686/15625)), ((106037/200000),(218979/250000)), ((530159/1000000),(218979/250000)), ((106037/200000),(876399/1000000)), ((176687/500000),(161567/250000)), ((123601/1000000),(391751/1000000)), ((124877/500000),(693793/1000000)), ((194937/500000),(783287/1000000)), ((367229/500000),1), ((126501/1000000),(244331/500000)), ((12353/100000),(253137/500000)), ((175647/250000),1)]
def cutGroup5 : List Cut := [⟨18,3,false,(218979/250000)⟩, ⟨18,4,true,(530159/1000000)⟩, ⟨19,3,true,(106037/200000)⟩, ⟨20,5,true,(106037/200000)⟩, ⟨0,11,true,(126501/1000000)⟩, ⟨1,0,false,(59691/125000)⟩, ⟨2,11,false,(244331/500000)⟩, ⟨3,2,false,(13686/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123601/1000000),(59691/125000)), ((12353/100000),(464521/1000000)), ((565583/1000000),(13686/15625)), ((106037/200000),(218979/250000)), ((530159/1000000),(13686/15625)), ((106037/200000),(876399/1000000)), ((176687/500000),(646257/1000000)), ((123601/1000000),(97931/250000)), ((124877/500000),(346881/500000)), ((194937/500000),(783287/1000000)), ((22953/31250),1), ((126501/1000000),(244331/500000)), ((12353/100000),(1582/3125)), ((702617/1000000),1)]
def cutGroup6 : List Cut := [⟨3,10,true,(22953/31250)⟩, ⟨4,13,true,(702617/1000000)⟩, ⟨6,12,false,(1582/3125)⟩, ⟨7,6,false,(646257/1000000)⟩, ⟨10,7,false,(97931/250000)⟩, ⟨11,1,false,(464521/1000000)⟩, ⟨12,8,false,(346881/500000)⟩, ⟨14,4,false,(13686/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨18,3,false,(13686/15625)⟩, ⟨18,4,true,(106037/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmp
