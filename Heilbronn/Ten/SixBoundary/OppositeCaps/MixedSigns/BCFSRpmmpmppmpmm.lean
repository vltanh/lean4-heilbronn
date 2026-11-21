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

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,0) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨369, false, (15085731423/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (5489635651/31500500000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3545337031073/10040000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,9) false (15085731423/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((15085731423/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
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
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (34818412450379/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-34818412450379/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(1,[234, 269]), (-1,[236, 249]), (-1,[239, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (-1,[36, 349]), (1,[39, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (-1,[36, 359]), (1,[39, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(1,[35, 456]), (-1,[45, 356]), (-1,[56, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (-1,[269, 379]), (1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (1,[369, 479]), (-1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (-1,[369, 25]), (1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(1,[367, 259]), (-1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 3 6 9
def clause : Clause := [[(-1,[36, 579]), (-1,[369, 57]), (1,[69, 357]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (1,[239, 67]), (-1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [[(-1,[35, 679]), (1,[356, 79]), (-1,[56, 379]), (-1,[36, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (-1,[69, 379]), (1,[79, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (1,[589, 247]), (-1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 9 0 3 4 5
def clause : Clause := [[(-1,[34, 259]), (-1,[345, 29]), (-1,[45, 239]), (1,[35, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (-1,[267, 379]), (1,[279, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (-1,[679, 23]), (-1,[279, 36]), (1,[269, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(1,[67, 259]), (-1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (8,4,5,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,0,6,7,8⟩
def clause : Clause := [[(1,[26, 278]), (-1,[27, 268]), (-1,[28, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,4,5,6,7⟩
def clause : Clause := [[(-1,[245, 267]), (-1,[246, 257]), (1,[247, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (-1,[67, 369]), (1,[69, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(1,[236, 678]), (-1,[267, 368]), (-1,[268, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,2,3,8,9⟩
def clause : Clause := [[(1,[236, 689]), (-1,[268, 369]), (-1,[269, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (-1,[47, 278]), (1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (-1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 6 0 4 8 9
def clause : Clause := [[(1,[48, 269]), (-1,[489, 26]), (-1,[89, 246]), (-1,[49, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [[(1,[34, 289]), (-1,[348, 29]), (-1,[48, 239]), (-1,[38, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 5 0 3 6 9
def clause : Clause := [[(-1,[36, 459]), (-1,[369, 45]), (-1,[69, 345]), (1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 7 9 2 4 6 8
def clause : Clause := [[(-1,[246, 789]), (1,[468, 279]), (-1,[268, 479]), (-1,[248, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 7 9 3 4 5 6
def clause : Clause := [[(-1,[345, 679]), (-1,[456, 379]), (1,[356, 479]), (-1,[346, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 3) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 21], ⟨67, false, (232171/1000000)⟩⟩, ⟨.polynomial 1, [19, 64, 58], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [20, 64, 58], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [19, 66, 36], ⟨69, false, (460021/1000000)⟩⟩, ⟨.polynomial 4, [74, 59, 72, 64, 21], ⟨29, true, (110897/1000000)⟩⟩, ⟨.polynomial 5, [73, 51, 71, 53, 8], ⟨24, true, (209631/1000000)⟩⟩, ⟨.polynomial 6, [59, 51, 56, 53, 17], ⟨269, true, (68553/500000)⟩⟩, ⟨.polynomial 7, [77, 40, 70, 57, 23], ⟨236, true, (54379/500000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (54379/500000)⟩, ⟨269, true, (68553/500000)⟩, ⟨24, true, (209631/1000000)⟩, ⟨29, true, (110897/1000000)⟩, ⟨69, false, (460021/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨356, false, (100899/200000)⟩, ⟨67, false, (232171/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 46, 69, 47, 27], ⟨358, true, (23921/200000)⟩⟩, ⟨.polynomial 9, [74, 42, 72, 46, 25], ⟨346, true, (74711/500000)⟩⟩, ⟨.polynomial 10, [71, 47, 70, 48, 29], ⟨389, true, (17149/100000)⟩⟩, ⟨.polynomial 11, [75, 44, 74, 47, 27], ⟨356, true, (30389/125000)⟩⟩, ⟨.polynomial 12, [71, 0, 69, 51, 30], ⟨456, true, (116699/1000000)⟩⟩, ⟨.polynomial 13, [76, 33, 67, 46, 9], ⟨368, true, (112807/1000000)⟩⟩, ⟨.polynomial 14, [76, 58, 70, 66, 11], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [61, 38, 55, 46, 20], ⟨489, true, (109507/1000000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (109507/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨368, true, (112807/1000000)⟩, ⟨456, true, (116699/1000000)⟩, ⟨356, true, (30389/125000)⟩, ⟨389, true, (17149/100000)⟩, ⟨346, true, (74711/500000)⟩, ⟨358, true, (23921/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 50, 71, 66, 32], ⟨129, true, (114759/1000000)⟩⟩, ⟨.polynomial 17, [67, 47, 60, 54, 23], ⟨359, true, (40487/250000)⟩⟩, ⟨.polynomial 18, [68, 39, 11, 50, 18], ⟨279, true, (32279/200000)⟩⟩, ⟨.polynomial 19, [0, 8, 59, 51, 28], ⟨789, true, (122471/1000000)⟩⟩, ⟨.polynomial 20, [63, 4, 60, 50, 26], ⟨589, true, (54247/500000)⟩⟩, ⟨.polynomial 21, [58, 42, 53, 49, 21], ⟨479, true, (13507/125000)⟩⟩, ⟨.polynomial 22, [71, 85, 9, 92, 69, 86, 41], ⟨256, true, (110667/1000000)⟩⟩, ⟨.polynomial 23, [0, 83, 48, 93, 66, 86, 41], ⟨269, true, (146831/1000000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (146831/1000000)⟩, ⟨256, true, (110667/1000000)⟩, ⟨479, true, (13507/125000)⟩, ⟨589, true, (54247/500000)⟩, ⟨789, true, (122471/1000000)⟩, ⟨279, true, (32279/200000)⟩, ⟨359, true, (40487/250000)⟩, ⟨129, true, (114759/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 67, 57, 93, 84, 1, 20], ⟨235, true, (39257/100000)⟩⟩, ⟨.polynomial 25, [46, 0, 57, 2, 58, 69, 29], ⟨367, true, (24153/250000)⟩⟩, ⟨.polynomial 26, [65, 93, 85, 18, 90, 73, 45], ⟨256, true, (12851/100000)⟩⟩, ⟨.polynomial 27, [92, 71, 66, 12, 86, 79, 45], ⟨247, true, (140771/1000000)⟩⟩, ⟨.polynomial 28, [22, 61, 75, 88, 95, 65, 37], ⟨46, true, (197653/1000000)⟩⟩, ⟨.polynomial 29, [76, 61, 71, 66, 1, 62, 38], ⟨467, true, (9791/100000)⟩⟩, ⟨.polynomial 30, [77, 19, 71, 67, 76, 63, 39], ⟨468, true, (79411/500000)⟩⟩, ⟨.polynomial 31, [94, 55, 64, 87, 91, 57, 27], ⟨357, true, (215507/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (215507/1000000)⟩, ⟨468, true, (79411/500000)⟩, ⟨467, true, (9791/100000)⟩, ⟨46, true, (197653/1000000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨256, true, (12851/100000)⟩, ⟨367, true, (24153/250000)⟩, ⟨235, true, (39257/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [102, 53, 92, 74, 27, 6, 41], ⟨67, true, (111429/1000000)⟩⟩, ⟨.polynomial 33, [72, 87, 92, 19, 97, 2, 52], ⟨568, true, (185063/1000000)⟩⟩, ⟨.polynomial 34, [98, 55, 91, 66, 97, 58, 32], ⟨79, true, (196509/1000000)⟩⟩, ⟨.polynomial 35, [20, 91, 79], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 36, [99, 7, 26], ⟨34, true, (17603/40000)⟩⟩, ⟨.polynomial 37, [55, 100, 25], ⟨56, false, (540383/1000000)⟩⟩, ⟨.polynomial 38, [101, 5, 12], ⟨37, true, (301041/1000000)⟩⟩, ⟨.polynomial 39, [102, 93, 25], ⟨38, true, (298807/1000000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (298807/1000000)⟩, ⟨37, true, (301041/1000000)⟩, ⟨56, false, (540383/1000000)⟩, ⟨34, true, (17603/40000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨79, true, (196509/1000000)⟩, ⟨568, true, (185063/1000000)⟩, ⟨67, true, (111429/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [98, 5, 18], ⟨49, true, (79513/200000)⟩⟩, ⟨.polynomial 41, [97, 8, 67], ⟨56, true, (297429/1000000)⟩⟩, ⟨.polynomial 42, [34, 89, 32], ⟨234, true, (17559/50000)⟩⟩, ⟨.polynomial 43, [35, 85, 17], ⟨237, true, (29837/100000)⟩⟩, ⟨.polynomial 44, [53, 25, 76], ⟨237, false, (249297/500000)⟩⟩, ⟨.polynomial 45, [92, 86, 14], ⟨248, true, (172411/500000)⟩⟩, ⟨.polynomial 46, [19, 87, 12], ⟨258, true, (406573/1000000)⟩⟩, ⟨.polynomial 47, [91, 28, 71], ⟨259, true, (69479/200000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (69479/200000)⟩, ⟨258, true, (406573/1000000)⟩, ⟨248, true, (172411/500000)⟩, ⟨237, false, (249297/500000)⟩, ⟨237, true, (29837/100000)⟩, ⟨234, true, (17559/50000)⟩, ⟨56, true, (297429/1000000)⟩, ⟨49, true, (79513/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨259, true, (69479/200000)⟩, ⟨258, true, (406573/1000000)⟩, ⟨248, true, (172411/500000)⟩, ⟨237, false, (249297/500000)⟩, ⟨237, true, (29837/100000)⟩, ⟨234, true, (17559/50000)⟩, ⟨56, true, (297429/1000000)⟩, ⟨49, true, (79513/200000)⟩, ⟨38, true, (298807/1000000)⟩, ⟨37, true, (301041/1000000)⟩, ⟨56, false, (540383/1000000)⟩, ⟨34, true, (17603/40000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨79, true, (196509/1000000)⟩, ⟨357, true, (215507/1000000)⟩, ⟨468, true, (79411/500000)⟩, ⟨467, true, (9791/100000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨256, true, (12851/100000)⟩, ⟨367, true, (24153/250000)⟩, ⟨269, true, (146831/1000000)⟩, ⟨479, true, (13507/125000)⟩, ⟨589, true, (54247/500000)⟩, ⟨789, true, (122471/1000000)⟩, ⟨279, true, (32279/200000)⟩, ⟨359, true, (40487/250000)⟩, ⟨129, true, (114759/1000000)⟩, ⟨489, true, (109507/1000000)⟩, ⟨356, true, (30389/125000)⟩, ⟨389, true, (17149/100000)⟩, ⟨358, true, (23921/200000)⟩, ⟨67, false, (232171/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 36, 37, 39, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 73, 75, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 92, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 111, 112, 114, 115, 116, 118] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [19, 57, 50], ⟨369, true, (70653/250000)⟩⟩, ⟨.polynomial 49, [17, 22, 51], ⟨469, true, (149483/500000)⟩⟩, ⟨.polynomial 50, [53, 52, 25], ⟨689, true, (308471/1000000)⟩⟩, ⟨.polynomial 51, [78, 43], ⟨29, true, (5571/50000)⟩⟩, ⟨.polynomial 52, [56, 14], ⟨59, true, (65811/500000)⟩⟩, ⟨.polynomial 53, [10], ⟨123, true, (17559/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [54, 34, 12, 82, 81, 1], ⟨69, true, (249467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [55, 35, 13, 83, 54, 32], ⟨369, false, (444219/1000000)⟩⟩]
def state6 : List Endpoint := [⟨369, false, (444219/1000000)⟩, ⟨69, true, (249467/1000000)⟩, ⟨123, true, (17559/50000)⟩, ⟨59, true, (65811/500000)⟩, ⟨29, true, (5571/50000)⟩, ⟨689, true, (308471/1000000)⟩, ⟨469, true, (149483/500000)⟩, ⟨369, true, (70653/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [56, 22, 80, 17, 89, 20], ⟨27, true, (2727/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 23, 81, 18, 80, 67, 62], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [57, 9, 3, 86, 58, 5], ⟨56, false, (466093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [58, 10, 4, 87, 58], ⟨69, false, (456409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [59, 11, 5, 88, 93, 80], ⟨236, true, (109161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,5, false⟩, [60, 12, 6, 89, 25, 54, 13], ⟨256, false, (276107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [61, 13, 7, 90, 25, 74], ⟨346, true, (18049/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [62, 14, 8, 91, 92, 40], ⟨356, true, (31729/125000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (31729/125000)⟩, ⟨346, true, (18049/100000)⟩, ⟨256, false, (276107/1000000)⟩, ⟨236, true, (109161/1000000)⟩, ⟨69, false, (456409/1000000)⟩, ⟨56, false, (466093/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨27, true, (2727/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [63, 15, 9, 92, 24, 45], ⟨368, true, (15083/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [64, 16, 10, 93, 91, 79, 72], ⟨456, true, (6613/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [65, 75, 31, 27, 92, 80, 73], ⟨457, true, (24199/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [66, 76, 32, 28, 26, 79], ⟨479, true, (27491/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [66, 0, 33, 93, 99, 86, 40], ⟨267, true, (49529/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [67, 1, 34, 94, 99, 23, 84], ⟨278, true, (341359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [68, 2, 35, 95, 92, 37, 19], ⟨678, true, (132903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 8, 89, 10, 35, 100, 97], ⟨56, true, (13607/40000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (13607/40000)⟩, ⟨678, true, (132903/1000000)⟩, ⟨278, true, (341359/1000000)⟩, ⟨267, true, (49529/500000)⟩, ⟨479, true, (27491/250000)⟩, ⟨457, true, (24199/200000)⟩, ⟨456, true, (6613/40000)⟩, ⟨368, true, (15083/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 9, 90, 11, 15, 33, 97], ⟨67, true, (15839/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 10, 91, 12, 90, 39, 6], ⟨567, true, (28723/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [29, 45, 5, 13, 94, 50], ⟨269, true, (34643/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [67, 26, 0, 14, 29, 88, 54], ⟨468, true, (189907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [68, 27, 1, 15, 29, 58, 50], ⟨568, true, (8917/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,1, true⟩, [69, 86, 53, 33, 23, 55], ⟨127, true, (15093/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 84, 0, 47, 30, 85, 83], ⟨579, true, (14999/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [66, 0, 55, 96, 97, 13, 29], ⟨467, true, (6697/50000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (6697/50000)⟩, ⟨579, true, (14999/125000)⟩, ⟨127, true, (15093/125000)⟩, ⟨568, true, (8917/40000)⟩, ⟨468, true, (189907/1000000)⟩, ⟨269, true, (34643/200000)⟩, ⟨567, true, (28723/250000)⟩, ⟨67, true, (15839/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨467, true, (6697/50000)⟩, ⟨579, true, (14999/125000)⟩, ⟨568, true, (8917/40000)⟩, ⟨468, true, (189907/1000000)⟩, ⟨269, true, (34643/200000)⟩, ⟨567, true, (28723/250000)⟩, ⟨67, true, (15839/125000)⟩, ⟨56, true, (13607/40000)⟩, ⟨678, true, (132903/1000000)⟩, ⟨278, true, (341359/1000000)⟩, ⟨267, true, (49529/500000)⟩, ⟨457, true, (24199/200000)⟩, ⟨368, true, (15083/125000)⟩, ⟨356, true, (31729/125000)⟩, ⟨256, false, (276107/1000000)⟩, ⟨236, true, (109161/1000000)⟩, ⟨69, false, (456409/1000000)⟩, ⟨56, false, (466093/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨369, false, (444219/1000000)⟩, ⟨69, true, (249467/1000000)⟩, ⟨59, true, (65811/500000)⟩, ⟨29, true, (5571/50000)⟩, ⟨689, true, (308471/1000000)⟩, ⟨469, true, (149483/500000)⟩, ⟨369, true, (70653/250000)⟩, ⟨234, true, (17559/50000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨256, true, (12851/100000)⟩, ⟨367, true, (24153/250000)⟩, ⟨789, true, (122471/1000000)⟩, ⟨129, true, (114759/1000000)⟩, ⟨67, false, (232171/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 37, 49, 50, 51, 55, 58, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [34, 23, 4, 59, 34], ⟨689, false, (15257/25000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [20, 51, 55, 30, 70, 21], ⟨79, true, (2469/12500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,4, true⟩, [21, 52, 56, 31, 28, 63, 40], ⟨247, false, (52063/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [22, 53, 57, 32, 66, 7], ⟨279, true, (45389/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [23, 54, 58, 33, 60, 28], ⟨479, true, (120673/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,2, false⟩, [4, 35, 55, 13, 77, 76, 27], ⟨27, true, (25071/200000)⟩⟩, ⟨.polynomial 54, [35, 11], ⟨35, true, (359177/500000)⟩⟩, ⟨.polynomial 0, [13, 57], ⟨39, true, (363281/500000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (363281/500000)⟩, ⟨35, true, (359177/500000)⟩, ⟨27, true, (25071/200000)⟩, ⟨479, true, (120673/1000000)⟩, ⟨279, true, (45389/250000)⟩, ⟨247, false, (52063/125000)⟩, ⟨79, true, (2469/12500)⟩, ⟨689, false, (15257/25000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [18, 58], ⟨239, true, (174727/250000)⟩⟩, ⟨.polynomial 56, [19, 59], ⟨289, true, (174727/250000)⟩⟩, ⟨.polynomial 57, [4, 77, 70], ⟨25, true, (62271/200000)⟩⟩, ⟨.polynomial 1, [59, 81, 18], ⟨356, false, (11083/25000)⟩⟩, ⟨.polynomial 58, [82, 77, 24], ⟨38, true, (38333/125000)⟩⟩, ⟨.polynomial 59, [81, 80, 24], ⟨45, true, (61399/200000)⟩⟩, ⟨.polynomial 60, [29, 42, 27], ⟨235, true, (491503/1000000)⟩⟩, ⟨.polynomial 61, [30, 25, 44], ⟨237, true, (304831/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (304831/1000000)⟩, ⟨235, true, (491503/1000000)⟩, ⟨45, true, (61399/200000)⟩, ⟨38, true, (38333/125000)⟩, ⟨356, false, (11083/25000)⟩, ⟨25, true, (62271/200000)⟩, ⟨289, true, (174727/250000)⟩, ⟨239, true, (174727/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [56, 12, 70], ⟨237, false, (478433/1000000)⟩⟩, ⟨.polynomial 63, [78, 76, 20], ⟨248, true, (375907/1000000)⟩⟩, ⟨.polynomial 64, [45, 14, 13], ⟨249, true, (443/1000)⟩⟩, ⟨.polynomial 65, [47, 78, 21], ⟨258, true, (88887/200000)⟩⟩, ⟨.polynomial 66, [80, 16, 21], ⟨259, true, (98637/250000)⟩⟩, ⟨.polynomial 67, [76, 75, 39], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 68, [27, 23, 72], ⟨569, true, (81971/250000)⟩⟩, ⟨.polynomial 69, [31, 73, 53], ⟨689, true, (174187/500000)⟩⟩]
def state12 : List Endpoint := [⟨689, true, (174187/500000)⟩, ⟨569, true, (81971/250000)⟩, ⟨139, true, (59747/200000)⟩, ⟨259, true, (98637/250000)⟩, ⟨258, true, (88887/200000)⟩, ⟨249, true, (443/1000)⟩, ⟨248, true, (375907/1000000)⟩, ⟨237, false, (478433/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [94, 45, 16, 31, 72], ⟨69, true, (5919/20000)⟩⟩, ⟨.polynomial 5, [98, 7, 96, 87, 60], ⟨24, true, (110253/500000)⟩⟩, ⟨.polynomial 71, [99, 16, 97, 57, 61], ⟨29, true, (29267/250000)⟩⟩, ⟨.polynomial 72, [42, 23, 18, 37, 10], ⟨269, true, (186131/1000000)⟩⟩, ⟨.polynomial 7, [102, 53, 98, 19, 75], ⟨236, true, (10971/100000)⟩⟩, ⟨.polynomial 8, [22, 86, 16, 87, 78], ⟨358, true, (126469/1000000)⟩⟩, ⟨.polynomial 10, [17, 86, 22, 87, 79], ⟨389, true, (184421/1000000)⟩⟩, ⟨.polynomial 73, [11, 83, 10, 84, 70], ⟨589, true, (117977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨589, true, (117977/1000000)⟩, ⟨389, true, (184421/1000000)⟩, ⟨358, true, (126469/1000000)⟩, ⟨236, true, (10971/100000)⟩, ⟨269, true, (186131/1000000)⟩, ⟨29, true, (29267/250000)⟩, ⟨24, true, (110253/500000)⟩, ⟨69, true, (5919/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [102, 9, 39, 57, 48], ⟨356, true, (5549/20000)⟩⟩, ⟨.polynomial 13, [103, 9, 98, 58, 49], ⟨368, true, (32143/250000)⟩⟩, ⟨.polynomial 75, [101, 84, 32, 39, 66], ⟨579, true, (134997/1000000)⟩⟩, ⟨.polynomial 15, [17, 3, 25, 88, 72], ⟨489, true, (16541/125000)⟩⟩, ⟨.polynomial 16, [9, 14, 102, 27, 83], ⟨129, true, (60077/500000)⟩⟩, ⟨.polynomial 76, [29, 87, 12, 91, 56], ⟨79, true, (214069/1000000)⟩⟩, ⟨.polynomial 17, [29, 90, 17, 94, 76], ⟨359, true, (199043/1000000)⟩⟩, ⟨.polynomial 18, [30, 89, 11, 93, 58], ⟨279, true, (23161/125000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (23161/125000)⟩, ⟨359, true, (199043/1000000)⟩, ⟨79, true, (214069/1000000)⟩, ⟨129, true, (60077/500000)⟩, ⟨489, true, (16541/125000)⟩, ⟨579, true, (134997/1000000)⟩, ⟨368, true, (32143/250000)⟩, ⟨356, true, (5549/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨279, true, (23161/125000)⟩, ⟨359, true, (199043/1000000)⟩, ⟨79, true, (214069/1000000)⟩, ⟨129, true, (60077/500000)⟩, ⟨489, true, (16541/125000)⟩, ⟨579, true, (134997/1000000)⟩, ⟨368, true, (32143/250000)⟩, ⟨356, true, (5549/20000)⟩, ⟨389, true, (184421/1000000)⟩, ⟨358, true, (126469/1000000)⟩, ⟨236, true, (10971/100000)⟩, ⟨269, true, (186131/1000000)⟩, ⟨29, true, (29267/250000)⟩, ⟨24, true, (110253/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨259, true, (98637/250000)⟩, ⟨249, true, (443/1000)⟩, ⟨248, true, (375907/1000000)⟩, ⟨237, true, (304831/1000000)⟩, ⟨235, true, (491503/1000000)⟩, ⟨45, true, (61399/200000)⟩, ⟨38, true, (38333/125000)⟩, ⟨356, false, (11083/25000)⟩, ⟨25, true, (62271/200000)⟩, ⟨289, true, (174727/250000)⟩, ⟨239, true, (174727/250000)⟩, ⟨39, true, (363281/500000)⟩, ⟨35, true, (359177/500000)⟩, ⟨27, true, (25071/200000)⟩, ⟨247, false, (52063/125000)⟩, ⟨467, true, (6697/50000)⟩, ⟨567, true, (28723/250000)⟩, ⟨67, true, (15839/125000)⟩, ⟨56, true, (13607/40000)⟩, ⟨678, true, (132903/1000000)⟩, ⟨278, true, (341359/1000000)⟩, ⟨267, true, (49529/500000)⟩, ⟨256, false, (276107/1000000)⟩, ⟨69, false, (456409/1000000)⟩, ⟨56, false, (466093/1000000)⟩, ⟨369, true, (70653/250000)⟩, ⟨256, true, (12851/100000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 45, 46, 47, 48, 49, 50, 54, 56, 57, 65, 68, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [0, 8, 24, 62, 48], ⟨789, true, (131701/1000000)⟩⟩, ⟨.polynomial 20, [16, 5, 25, 61, 48], ⟨589, true, (133723/1000000)⟩⟩, ⟨.polynomial 77, [19, 28, 6, 81, 18, 23, 45], ⟨34, true, (1502/3125)⟩⟩, ⟨.polynomial 78, [20, 5, 7, 31, 27, 77, 50], ⟨78, true, (184891/1000000)⟩⟩, ⟨.polynomial 25, [62, 23, 66, 45, 44, 72, 49], ⟨367, true, (111481/1000000)⟩⟩, ⟨.polynomial 26, [71, 82, 25, 15, 32, 74, 62], ⟨256, true, (67639/500000)⟩⟩, ⟨.polynomial 79, [67, 17, 4, 75, 66, 73, 43], ⟨489, true, (139059/1000000)⟩⟩, ⟨.polynomial 27, [4, 75, 73, 35, 27, 25, 63], ⟨247, true, (175429/1000000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (175429/1000000)⟩, ⟨489, true, (139059/1000000)⟩, ⟨256, true, (67639/500000)⟩, ⟨367, true, (111481/1000000)⟩, ⟨78, true, (184891/1000000)⟩, ⟨34, true, (1502/3125)⟩, ⟨589, true, (133723/1000000)⟩, ⟨789, true, (131701/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [69, 8, 1, 76, 68, 43, 37], ⟨589, true, (148643/1000000)⟩⟩, ⟨.polynomial 81, [6, 24, 75, 21, 29, 34, 65], ⟨249, true, (477647/1000000)⟩⟩, ⟨.polynomial 82, [27, 50, 3, 20, 0, 16, 53], ⟨346, true, (52169/250000)⟩⟩, ⟨.polynomial 28, [24, 51, 80, 37, 88, 75, 59], ⟨46, true, (103381/500000)⟩⟩, ⟨.polynomial 30, [81, 20, 79, 76, 29, 52, 60], ⟨468, true, (12383/62500)⟩⟩, ⟨.polynomial 31, [88, 18, 53, 86, 39, 44, 51], ⟨357, true, (267991/1000000)⟩⟩, ⟨.polynomial 33, [80, 85, 34, 20, 41, 1, 71], ⟨568, true, (233511/1000000)⟩⟩, ⟨.polynomial 83, [12, 20, 81, 17, 35, 77, 71], ⟨479, true, (27353/200000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (27353/200000)⟩, ⟨568, true, (233511/1000000)⟩, ⟨357, true, (267991/1000000)⟩, ⟨468, true, (12383/62500)⟩, ⟨46, true, (103381/500000)⟩, ⟨346, true, (52169/250000)⟩, ⟨249, true, (477647/1000000)⟩, ⟨589, true, (148643/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [43, 74, 49, 78, 91, 21, 38], ⟨79, true, (125189/500000)⟩⟩, ⟨.polynomial 36, [92, 5, 6], ⟨34, true, (254219/500000)⟩⟩, ⟨.polynomial 38, [93, 50, 13], ⟨37, true, (331193/1000000)⟩⟩, ⟨.polynomial 39, [94, 90, 25], ⟨38, true, (78643/250000)⟩⟩, ⟨.polynomial 84, [75, 3, 82], ⟨37, false, (488643/1000000)⟩⟩, ⟨.polynomial 40, [95, 4, 5], ⟨49, true, (480143/1000000)⟩⟩, ⟨.polynomial 42, [32, 91, 11], ⟨234, true, (205693/500000)⟩⟩, ⟨.polynomial 43, [33, 59, 18], ⟨237, true, (320249/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (320249/1000000)⟩, ⟨234, true, (205693/500000)⟩, ⟨49, true, (480143/1000000)⟩, ⟨37, false, (488643/1000000)⟩, ⟨38, true, (78643/250000)⟩, ⟨37, true, (331193/1000000)⟩, ⟨34, true, (254219/500000)⟩, ⟨79, true, (125189/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [72, 24, 86], ⟨237, false, (474701/1000000)⟩⟩, ⟨.polynomial 45, [94, 92, 12], ⟨248, true, (6002/15625)⟩⟩, ⟨.polynomial 46, [20, 93, 11], ⟨258, true, (461789/1000000)⟩⟩, ⟨.polynomial 47, [95, 27, 32], ⟨259, true, (82657/200000)⟩⟩, ⟨.polynomial 48, [23, 90, 86], ⟨369, true, (297481/1000000)⟩⟩, ⟨.polynomial 49, [59, 13, 87], ⟨469, true, (72741/200000)⟩⟩, ⟨.polynomial 85, [61, 35, 88], ⟨569, true, (342889/1000000)⟩⟩, ⟨.polynomial 50, [65, 89, 30], ⟨689, true, (89401/250000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (89401/250000)⟩, ⟨569, true, (342889/1000000)⟩, ⟨469, true, (72741/200000)⟩, ⟨369, true, (297481/1000000)⟩, ⟨259, true, (82657/200000)⟩, ⟨258, true, (461789/1000000)⟩, ⟨248, true, (6002/15625)⟩, ⟨237, false, (474701/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨689, true, (89401/250000)⟩, ⟨569, true, (342889/1000000)⟩, ⟨469, true, (72741/200000)⟩, ⟨369, true, (297481/1000000)⟩, ⟨259, true, (82657/200000)⟩, ⟨258, true, (461789/1000000)⟩, ⟨248, true, (6002/15625)⟩, ⟨237, false, (474701/1000000)⟩, ⟨237, true, (320249/1000000)⟩, ⟨234, true, (205693/500000)⟩, ⟨49, true, (480143/1000000)⟩, ⟨37, false, (488643/1000000)⟩, ⟨38, true, (78643/250000)⟩, ⟨37, true, (331193/1000000)⟩, ⟨34, true, (254219/500000)⟩, ⟨79, true, (125189/500000)⟩, ⟨357, true, (267991/1000000)⟩, ⟨468, true, (12383/62500)⟩, ⟨589, true, (148643/1000000)⟩, ⟨247, true, (175429/1000000)⟩, ⟨489, true, (139059/1000000)⟩, ⟨256, true, (67639/500000)⟩, ⟨367, true, (111481/1000000)⟩, ⟨78, true, (184891/1000000)⟩, ⟨789, true, (131701/1000000)⟩, ⟨279, true, (23161/125000)⟩, ⟨359, true, (199043/1000000)⟩, ⟨129, true, (60077/500000)⟩, ⟨579, true, (134997/1000000)⟩, ⟨356, true, (5549/20000)⟩, ⟨389, true, (184421/1000000)⟩, ⟨358, true, (126469/1000000)⟩, ⟨269, true, (186131/1000000)⟩, ⟨29, true, (29267/250000)⟩, ⟨139, true, (59747/200000)⟩, ⟨45, true, (61399/200000)⟩, ⟨25, true, (62271/200000)⟩, ⟨289, true, (174727/250000)⟩, ⟨239, true, (174727/250000)⟩, ⟨39, true, (363281/500000)⟩, ⟨35, true, (359177/500000)⟩, ⟨56, true, (13607/40000)⟩, ⟨56, false, (466093/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 37, 39, 40, 41, 43, 44, 46, 52, 55, 56, 57, 58, 59, 65, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [1, 42], ⟨59, true, (23333/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [57, 30, 42, 76, 40, 0], ⟨69, true, (30179/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [58, 31, 43, 77, 57, 28], ⟨369, false, (199853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [59, 19, 76, 16, 82, 39], ⟨27, true, (31879/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [60, 20, 77, 17, 60], ⟨357, false, (226151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 21, 78, 18, 77, 39, 64], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, false⟩, [61, 9, 4, 81, 63, 16], ⟨46, false, (48199/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [62, 10, 5, 82, 63, 6], ⟨56, false, (444277/1000000)⟩⟩]
def state19 : List Endpoint := [⟨56, false, (444277/1000000)⟩, ⟨46, false, (48199/125000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨357, false, (226151/500000)⟩, ⟨27, true, (31879/250000)⟩, ⟨369, false, (199853/500000)⟩, ⟨69, true, (30179/100000)⟩, ⟨59, true, (23333/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [63, 11, 6, 83, 63], ⟨69, false, (22077/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [64, 12, 7, 84, 88, 47], ⟨236, true, (27843/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,5, false⟩, [65, 13, 8, 85, 46, 59, 14], ⟨256, false, (242081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [66, 14, 9, 86, 25, 75], ⟨346, true, (106399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [67, 15, 10, 87, 24, 42], ⟨368, true, (66543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, true⟩, [68, 16, 11, 88, 65, 56], ⟨569, false, (158893/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [69, 76, 29, 27, 49, 80, 74], ⟨457, true, (126099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [70, 77, 30, 28, 25, 79], ⟨479, true, (137157/1000000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (137157/1000000)⟩, ⟨457, true, (126099/1000000)⟩, ⟨569, false, (158893/250000)⟩, ⟨368, true, (66543/500000)⟩, ⟨346, true, (106399/500000)⟩, ⟨256, false, (242081/1000000)⟩, ⟨236, true, (27843/250000)⟩, ⟨69, false, (22077/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [70, 0, 31, 90, 93, 85, 48], ⟨267, true, (103481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [71, 1, 32, 91, 93, 23, 54], ⟨278, true, (11191/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [72, 2, 33, 92, 89, 35, 18], ⟨678, true, (154633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 7, 88, 9, 55, 59, 54], ⟨56, true, (73273/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 8, 89, 10, 16, 33, 94], ⟨67, true, (34423/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 9, 90, 11, 89, 37, 6], ⟨567, true, (123243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [29, 44, 5, 12, 60, 47], ⟨269, true, (195827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [71, 26, 0, 13, 29, 88, 43], ⟨468, true, (214827/1000000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (214827/1000000)⟩, ⟨269, true, (195827/1000000)⟩, ⟨567, true, (123243/1000000)⟩, ⟨67, true, (34423/250000)⟩, ⟨56, true, (73273/200000)⟩, ⟨678, true, (154633/1000000)⟩, ⟨278, true, (11191/31250)⟩, ⟨267, true, (103481/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [72, 86, 49, 32, 29, 55, 42], ⟨578, true, (88657/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [22, 83, 87, 47, 100, 16], ⟨67, false, (42887/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [23, 84, 88, 48, 38, 97, 77], ⟨78, false, (74759/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,4, true⟩, [24, 85, 89, 49, 36, 96, 74], ⟨247, false, (351269/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [25, 86, 90, 50, 66, 5], ⟨279, true, (104089/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [26, 87, 91, 51, 93, 31], ⟨479, true, (5967/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [16, 88, 58, 8, 66, 107, 63], ⟨27, true, (129617/1000000)⟩⟩, ⟨.polynomial 54, [53, 9], ⟨35, true, (370787/500000)⟩⟩]
def state22 : List Endpoint := [⟨35, true, (370787/500000)⟩, ⟨27, true, (129617/1000000)⟩, ⟨479, true, (5967/40000)⟩, ⟨279, true, (104089/500000)⟩, ⟨247, false, (351269/1000000)⟩, ⟨78, false, (74759/200000)⟩, ⟨67, false, (42887/200000)⟩, ⟨578, true, (88657/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨35, true, (370787/500000)⟩, ⟨27, true, (129617/1000000)⟩, ⟨479, true, (5967/40000)⟩, ⟨279, true, (104089/500000)⟩, ⟨247, false, (351269/1000000)⟩, ⟨78, false, (74759/200000)⟩, ⟨67, false, (42887/200000)⟩, ⟨578, true, (88657/500000)⟩, ⟨468, true, (214827/1000000)⟩, ⟨567, true, (123243/1000000)⟩, ⟨67, true, (34423/250000)⟩, ⟨56, true, (73273/200000)⟩, ⟨678, true, (154633/1000000)⟩, ⟨278, true, (11191/31250)⟩, ⟨267, true, (103481/1000000)⟩, ⟨457, true, (126099/1000000)⟩, ⟨368, true, (66543/500000)⟩, ⟨256, false, (242081/1000000)⟩, ⟨236, true, (27843/250000)⟩, ⟨69, false, (22077/50000)⟩, ⟨56, false, (444277/1000000)⟩, ⟨46, false, (48199/125000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨357, false, (226151/500000)⟩, ⟨369, false, (199853/500000)⟩, ⟨369, true, (297481/1000000)⟩, ⟨37, false, (488643/1000000)⟩, ⟨79, true, (125189/500000)⟩, ⟨589, true, (148643/1000000)⟩, ⟨247, true, (175429/1000000)⟩, ⟨256, true, (67639/500000)⟩, ⟨367, true, (111481/1000000)⟩, ⟨78, true, (184891/1000000)⟩, ⟨789, true, (131701/1000000)⟩, ⟨129, true, (60077/500000)⟩, ⟨579, true, (134997/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 27, 29, 35, 43, 47, 50, 51, 53, 54, 55, 56, 59, 60, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [10, 49], ⟨39, true, (368771/500000)⟩⟩, ⟨.polynomial 55, [15, 50], ⟨239, true, (703331/1000000)⟩⟩, ⟨.polynomial 56, [16, 51], ⟨289, true, (703331/1000000)⟩⟩, ⟨.polynomial 57, [4, 66, 61], ⟨25, true, (315617/1000000)⟩⟩, ⟨.polynomial 1, [51, 69, 15], ⟨356, false, (41713/100000)⟩⟩, ⟨.polynomial 86, [70, 15, 36], ⟨37, true, (342173/1000000)⟩⟩, ⟨.polynomial 58, [71, 67, 22], ⟨38, true, (159543/500000)⟩⟩, ⟨.polynomial 59, [71, 70, 22], ⟨45, true, (312099/1000000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (312099/1000000)⟩, ⟨38, true, (159543/500000)⟩, ⟨37, true, (342173/1000000)⟩, ⟨356, false, (41713/100000)⟩, ⟨25, true, (315617/1000000)⟩, ⟨289, true, (703331/1000000)⟩, ⟨239, true, (703331/1000000)⟩, ⟨39, true, (368771/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 87, [28, 18, 17], ⟨57, false, (91671/500000)⟩⟩, ⟨.polynomial 88, [72, 41, 16], ⟨58, true, (91041/200000)⟩⟩, ⟨.polynomial 61, [28, 24, 41], ⟨237, true, (163167/500000)⟩⟩, ⟨.polynomial 62, [51, 14, 63], ⟨237, false, (451811/1000000)⟩⟩, ⟨.polynomial 62, [52, 1, 64], ⟨279, false, (66731/200000)⟩⟩, ⟨.polynomial 63, [72, 70, 21], ⟨248, true, (400827/1000000)⟩⟩, ⟨.polynomial 64, [43, 17, 16], ⟨249, true, (266391/500000)⟩⟩, ⟨.polynomial 66, [73, 18, 50], ⟨259, true, (17447/40000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (17447/40000)⟩, ⟨249, true, (266391/500000)⟩, ⟨248, true, (400827/1000000)⟩, ⟨279, false, (66731/200000)⟩, ⟨237, false, (451811/1000000)⟩, ⟨237, true, (163167/500000)⟩, ⟨58, true, (91041/200000)⟩, ⟨57, false, (91671/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [69, 68, 38], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 68, [26, 52, 66], ⟨569, true, (8781/25000)⟩⟩, ⟨.polynomial 69, [30, 67, 51], ⟨689, true, (189667/500000)⟩⟩, ⟨.polynomial 71, [87, 16, 85, 53, 56], ⟨29, true, (5969/50000)⟩⟩, ⟨.polynomial 72, [38, 23, 18, 34, 8], ⟨269, true, (53101/250000)⟩⟩, ⟨.polynomial 7, [90, 46, 86, 19, 67], ⟨236, true, (55933/500000)⟩⟩, ⟨.polynomial 8, [22, 77, 15, 78, 70], ⟨358, true, (130931/1000000)⟩⟩, ⟨.polynomial 10, [16, 77, 22, 78, 71], ⟨389, true, (94909/500000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (94909/500000)⟩, ⟨358, true, (130931/1000000)⟩, ⟨236, true, (55933/500000)⟩, ⟨269, true, (53101/250000)⟩, ⟨29, true, (5969/50000)⟩, ⟨689, true, (189667/500000)⟩, ⟨569, true, (8781/25000)⟩, ⟨139, true, (300829/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 89, [24, 75, 16, 1, 68], ⟨345, true, (25061/200000)⟩⟩, ⟨.polynomial 74, [90, 7, 36, 50, 20], ⟨69, true, (339587/1000000)⟩⟩, ⟨.polynomial 74, [91, 8, 37, 51, 45], ⟨356, true, (320813/1000000)⟩⟩, ⟨.polynomial 13, [92, 8, 88, 52, 46], ⟨368, true, (28511/200000)⟩⟩, ⟨.polynomial 14, [22, 86, 91, 17, 51], ⟨27, true, (68727/500000)⟩⟩, ⟨.polynomial 75, [92, 78, 56, 38, 35], ⟨579, true, (92117/500000)⟩⟩, ⟨.polynomial 90, [19, 79, 44, 82, 17], ⟨367, true, (59901/500000)⟩⟩, ⟨.polynomial 15, [17, 59, 28, 82, 69], ⟨489, true, (151259/1000000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (151259/1000000)⟩, ⟨367, true, (59901/500000)⟩, ⟨579, true, (92117/500000)⟩, ⟨27, true, (68727/500000)⟩, ⟨368, true, (28511/200000)⟩, ⟨356, true, (320813/1000000)⟩, ⟨69, true, (339587/1000000)⟩, ⟨345, true, (25061/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 16, [12, 15, 94, 30, 78], ⟨129, true, (121779/1000000)⟩⟩, ⟨.polynomial 76, [32, 82, 7, 85, 57], ⟨79, true, (31327/125000)⟩⟩, ⟨.polynomial 18, [32, 83, 13, 86, 58], ⟨279, true, (26633/125000)⟩⟩, ⟨.polynomial 20, [19, 3, 32, 85, 74], ⟨589, true, (74949/500000)⟩⟩, ⟨.polynomial 77, [22, 35, 4, 105, 21, 29, 72], ⟨34, true, (54729/100000)⟩⟩, ⟨.polynomial 91, [51, 36, 86, 106, 2, 102, 63], ⟨269, true, (214441/1000000)⟩⟩, ⟨.polynomial 92, [13, 99, 89, 103, 93, 49, 59], ⟨358, true, (28203/200000)⟩⟩, ⟨.polynomial 93, [90, 33, 0, 103, 94, 102, 44], ⟨345, true, (28671/200000)⟩⟩]
def state27 : List Endpoint := [⟨345, true, (28671/200000)⟩, ⟨358, true, (28203/200000)⟩, ⟨269, true, (214441/1000000)⟩, ⟨34, true, (54729/100000)⟩, ⟨589, true, (74949/500000)⟩, ⟨279, true, (26633/125000)⟩, ⟨79, true, (31327/125000)⟩, ⟨129, true, (121779/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨345, true, (28671/200000)⟩, ⟨358, true, (28203/200000)⟩, ⟨269, true, (214441/1000000)⟩, ⟨34, true, (54729/100000)⟩, ⟨589, true, (74949/500000)⟩, ⟨279, true, (26633/125000)⟩, ⟨79, true, (31327/125000)⟩, ⟨129, true, (121779/1000000)⟩, ⟨367, true, (59901/500000)⟩, ⟨579, true, (92117/500000)⟩, ⟨27, true, (68727/500000)⟩, ⟨368, true, (28511/200000)⟩, ⟨356, true, (320813/1000000)⟩, ⟨69, true, (339587/1000000)⟩, ⟨389, true, (94909/500000)⟩, ⟨236, true, (55933/500000)⟩, ⟨29, true, (5969/50000)⟩, ⟨248, true, (400827/1000000)⟩, ⟨237, true, (163167/500000)⟩, ⟨58, true, (91041/200000)⟩, ⟨57, false, (91671/500000)⟩, ⟨45, true, (312099/1000000)⟩, ⟨38, true, (159543/500000)⟩, ⟨356, false, (41713/100000)⟩, ⟨25, true, (315617/1000000)⟩, ⟨239, true, (703331/1000000)⟩, ⟨39, true, (368771/500000)⟩, ⟨35, true, (370787/500000)⟩, ⟨247, false, (351269/1000000)⟩, ⟨67, false, (42887/200000)⟩, ⟨567, true, (123243/1000000)⟩, ⟨67, true, (34423/250000)⟩, ⟨56, true, (73273/200000)⟩, ⟨678, true, (154633/1000000)⟩, ⟨278, true, (11191/31250)⟩, ⟨267, true, (103481/1000000)⟩, ⟨256, false, (242081/1000000)⟩, ⟨69, false, (22077/50000)⟩, ⟨369, true, (297481/1000000)⟩, ⟨256, true, (67639/500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (34818412450379/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 20, 26, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 44, 46, 49, 50, 51, 52, 53, 54, 57, 59, 65, 70, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 94, [51, 24, 6, 39, 13, 58, 29], ⟨259, true, (442263/1000000)⟩⟩, ⟨.polynomial 79, [54, 3, 5, 60, 53, 58, 37], ⟨489, true, (35139/200000)⟩⟩, ⟨.polynomial 27, [5, 60, 2, 12, 23, 20, 51], ⟨247, true, (196751/1000000)⟩⟩, ⟨.polynomial 80, [56, 8, 1, 61, 55, 37, 31], ⟨589, true, (197737/1000000)⟩⟩, ⟨.polynomial 81, [7, 3, 4, 20, 25, 29, 53], ⟨249, true, (546117/1000000)⟩⟩, ⟨.polynomial 82, [22, 43, 3, 20, 0, 16, 45], ⟨346, true, (49457/200000)⟩⟩, ⟨.polynomial 30, [65, 20, 63, 61, 23, 44, 49], ⟨468, true, (216063/1000000)⟩⟩, ⟨.polynomial 31, [71, 16, 45, 69, 33, 37, 44], ⟨357, true, (12293/40000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (12293/40000)⟩, ⟨468, true, (216063/1000000)⟩, ⟨346, true, (49457/200000)⟩, ⟨249, true, (546117/1000000)⟩, ⟨589, true, (197737/1000000)⟩, ⟨247, true, (196751/1000000)⟩, ⟨489, true, (35139/200000)⟩, ⟨259, true, (442263/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [11, 17, 8, 14, 29, 62, 57], ⟨479, true, (189141/1000000)⟩⟩, ⟨.polynomial 34, [36, 60, 41, 63, 73, 18, 32], ⟨79, true, (72023/250000)⟩⟩, ⟨.polynomial 95, [11, 0, 29, 64, 32, 19, 59], ⟨789, true, (161719/1000000)⟩⟩, ⟨.polynomial 35, [21, 73, 69], ⟨25, true, (161727/500000)⟩⟩, ⟨.polynomial 37, [76, 44, 24], ⟨35, true, (390089/500000)⟩⟩, ⟨.polynomial 38, [77, 44, 21], ⟨37, true, (175247/500000)⟩⟩, ⟨.polynomial 39, [78, 75, 25], ⟨38, true, (65711/200000)⟩⟩, ⟨.polynomial 84, [1, 63, 5], ⟨379, false, (38687/200000)⟩⟩]
def state29 : List Endpoint := [⟨379, false, (38687/200000)⟩, ⟨38, true, (65711/200000)⟩, ⟨37, true, (175247/500000)⟩, ⟨35, true, (390089/500000)⟩, ⟨25, true, (161727/500000)⟩, ⟨789, true, (161719/1000000)⟩, ⟨79, true, (72023/250000)⟩, ⟨479, true, (189141/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [79, 6, 7], ⟨49, true, (570233/1000000)⟩⟩, ⟨.polynomial 96, [37, 7, 26], ⟨59, true, (36123/125000)⟩⟩, ⟨.polynomial 42, [33, 77, 12], ⟨234, true, (452151/1000000)⟩⟩, ⟨.polynomial 43, [34, 54, 27], ⟨237, true, (335149/1000000)⟩⟩, ⟨.polynomial 44, [63, 25, 74], ⟨237, false, (17877/40000)⟩⟩, ⟨.polynomial 45, [80, 78, 14], ⟨248, true, (402063/1000000)⟩⟩, ⟨.polynomial 47, [80, 27, 31], ⟨259, true, (245149/500000)⟩⟩, ⟨.polynomial 97, [28, 63, 12], ⟨278, false, (31357/62500)⟩⟩]
def state30 : List Endpoint := [⟨278, false, (31357/62500)⟩, ⟨259, true, (245149/500000)⟩, ⟨248, true, (402063/1000000)⟩, ⟨237, false, (17877/40000)⟩, ⟨237, true, (335149/1000000)⟩, ⟨234, true, (452151/1000000)⟩, ⟨59, true, (36123/125000)⟩, ⟨49, true, (570233/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 97, [58, 29, 13], ⟨289, true, (146579/200000)⟩⟩, ⟨.polynomial 98, [17, 9, 34], ⟨359, true, (74531/250000)⟩⟩, ⟨.polynomial 48, [34, 80, 77], ⟨369, true, (152901/500000)⟩⟩, ⟨.polynomial 50, [60, 78, 16], ⟨689, true, (51169/125000)⟩⟩, ⟨.polynomial 99, [6, 4], ⟨478, true, (102439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 41, 61, 93, 77, 3], ⟨369, false, (91083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [79, 22, 92, 16, 98, 18], ⟨27, true, (139211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [80, 23, 93, 17, 80], ⟨357, false, (433001/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (433001/1000000)⟩, ⟨27, true, (139211/1000000)⟩, ⟨369, false, (91083/250000)⟩, ⟨478, true, (102439/500000)⟩, ⟨689, true, (51169/125000)⟩, ⟨369, true, (152901/500000)⟩, ⟨359, true, (74531/250000)⟩, ⟨289, true, (146579/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,4, false⟩, [80, 5, 45, 96, 82, 15], ⟨46, false, (91811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [81, 6, 46, 97, 82, 15], ⟨56, false, (212037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [82, 7, 47, 98, 82], ⟨69, false, (433219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [83, 8, 48, 99, 103, 60], ⟨236, true, (28199/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,5, false⟩, [84, 9, 49, 100, 24, 80, 13], ⟨256, false, (109191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [85, 10, 50, 101, 58, 37, 89], ⟨456, true, (1213/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [86, 92, 28, 24, 59, 38, 90], ⟨457, true, (5397/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [86, 30, 29, 102, 105, 98, 41], ⟨267, true, (106667/1000000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (106667/1000000)⟩, ⟨457, true, (5397/40000)⟩, ⟨456, true, (1213/6250)⟩, ⟨256, false, (109191/500000)⟩, ⟨236, true, (28199/250000)⟩, ⟨69, false, (433219/1000000)⟩, ⟨56, false, (212037/500000)⟩, ⟨46, false, (91811/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨267, true, (106667/1000000)⟩, ⟨457, true, (5397/40000)⟩, ⟨456, true, (1213/6250)⟩, ⟨256, false, (109191/500000)⟩, ⟨236, true, (28199/250000)⟩, ⟨69, false, (433219/1000000)⟩, ⟨56, false, (212037/500000)⟩, ⟨46, false, (91811/250000)⟩, ⟨357, false, (433001/1000000)⟩, ⟨27, true, (139211/1000000)⟩, ⟨369, false, (91083/250000)⟩, ⟨478, true, (102439/500000)⟩, ⟨689, true, (51169/125000)⟩, ⟨369, true, (152901/500000)⟩, ⟨359, true, (74531/250000)⟩, ⟨289, true, (146579/200000)⟩, ⟨248, true, (402063/1000000)⟩, ⟨237, false, (17877/40000)⟩, ⟨237, true, (335149/1000000)⟩, ⟨234, true, (452151/1000000)⟩, ⟨59, true, (36123/125000)⟩, ⟨38, true, (65711/200000)⟩, ⟨37, true, (175247/500000)⟩, ⟨35, true, (390089/500000)⟩, ⟨25, true, (161727/500000)⟩, ⟨789, true, (161719/1000000)⟩, ⟨79, true, (72023/250000)⟩, ⟨479, true, (189141/1000000)⟩, ⟨357, true, (12293/40000)⟩, ⟨468, true, (216063/1000000)⟩, ⟨346, true, (49457/200000)⟩, ⟨589, true, (197737/1000000)⟩, ⟨247, true, (196751/1000000)⟩, ⟨489, true, (35139/200000)⟩, ⟨345, true, (28671/200000)⟩, ⟨358, true, (28203/200000)⟩, ⟨279, true, (26633/125000)⟩, ⟨129, true, (121779/1000000)⟩, ⟨367, true, (59901/500000)⟩, ⟨579, true, (92117/500000)⟩, ⟨368, true, (28511/200000)⟩, ⟨356, true, (320813/1000000)⟩, ⟨29, true, (5969/50000)⟩, ⟨45, true, (312099/1000000)⟩, ⟨239, true, (703331/1000000)⟩, ⟨567, true, (123243/1000000)⟩, ⟨67, true, (34423/250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 45, 47, 48, 49, 51, 52, 56, 61, 65, 70, 71, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [53, 27, 26, 67, 69, 16, 15], ⟨278, true, (93247/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [54, 28, 27, 68, 66, 30, 13], ⟨678, true, (42877/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 47, 48, 68, 23, 37, 42], ⟨378, true, (97927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 33, 66, 7, 27, 26, 46], ⟨56, true, (382311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 34, 67, 8, 13, 26, 71], ⟨67, true, (73299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 35, 68, 9, 67, 33, 6], ⟨567, true, (65183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [23, 44, 6, 10, 50, 42], ⟨269, true, (55409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [57, 20, 0, 11, 57], ⟨269, false, (334391/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, false, (334391/1000000)⟩, ⟨269, true, (55409/250000)⟩, ⟨567, true, (65183/500000)⟩, ⟨67, true, (73299/500000)⟩, ⟨56, true, (382311/1000000)⟩, ⟨378, true, (97927/500000)⟩, ⟨678, true, (42877/250000)⟩, ⟨278, true, (93247/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [58, 21, 1, 12, 24, 68, 41], ⟨468, true, (230903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [59, 68, 45, 27, 73, 56], ⟨278, false, (246957/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [0, 8, 71, 10, 0], ⟨268, false, (215739/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [58, 23, 4, 72, 58], ⟨689, false, (561859/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [22, 68, 71, 50, 80, 17], ⟨67, false, (23539/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [23, 69, 72, 51, 34, 78, 65], ⟨78, false, (321417/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,4, true⟩, [24, 70, 73, 52, 33, 77, 63], ⟨247, false, (72467/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,8, true⟩, [25, 71, 74, 53, 79, 4, 62], ⟨278, false, (230177/500000)⟩⟩]
def state34 : List Endpoint := [⟨278, false, (230177/500000)⟩, ⟨247, false, (72467/250000)⟩, ⟨78, false, (321417/1000000)⟩, ⟨67, false, (23539/125000)⟩, ⟨689, false, (561859/1000000)⟩, ⟨268, false, (215739/1000000)⟩, ⟨278, false, (246957/500000)⟩, ⟨468, true, (230903/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [26, 72, 75, 54, 60, 9], ⟨279, true, (59027/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 6,8, true⟩, [27, 73, 76, 55, 57, 5], ⟨678, false, (238629/1000000)⟩⟩, ⟨.polynomial 0, [13, 74], ⟨39, true, (46653/62500)⟩⟩, ⟨.polynomial 55, [19, 75], ⟨239, true, (706517/1000000)⟩⟩, ⟨.polynomial 57, [29, 86, 82], ⟨25, true, (325211/1000000)⟩⟩, ⟨.polynomial 1, [89, 17, 62], ⟨35, true, (199031/250000)⟩⟩, ⟨.polynomial 1, [77, 90, 18], ⟨356, false, (12537/31250)⟩⟩, ⟨.polynomial 86, [91, 18, 61], ⟨37, true, (1797/5000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (1797/5000)⟩, ⟨356, false, (12537/31250)⟩, ⟨35, true, (199031/250000)⟩, ⟨25, true, (325211/1000000)⟩, ⟨239, true, (706517/1000000)⟩, ⟨39, true, (46653/62500)⟩, ⟨678, false, (238629/1000000)⟩, ⟨279, true, (59027/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [91, 90, 25], ⟨45, true, (12837/40000)⟩⟩, ⟨.polynomial 61, [29, 25, 63], ⟨237, true, (67853/200000)⟩⟩, ⟨.polynomial 62, [76, 9, 85], ⟨237, false, (423881/1000000)⟩⟩, ⟨.polynomial 62, [77, 1, 86], ⟨279, false, (80181/250000)⟩⟩, ⟨.polynomial 63, [91, 89, 19], ⟨248, true, (416903/1000000)⟩⟩, ⟨.polynomial 64, [61, 12, 56], ⟨249, true, (311/500)⟩⟩, ⟨.polynomial 100, [29, 13, 55], ⟨289, true, (154163/200000)⟩⟩, ⟨.polynomial 68, [25, 70, 87], ⟨569, true, (1019/2500)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (1019/2500)⟩, ⟨289, true, (154163/200000)⟩, ⟨249, true, (311/500)⟩, ⟨248, true, (416903/1000000)⟩, ⟨279, false, (80181/250000)⟩, ⟨237, false, (423881/1000000)⟩, ⟨237, true, (67853/200000)⟩, ⟨45, true, (12837/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨569, true, (1019/2500)⟩, ⟨289, true, (154163/200000)⟩, ⟨249, true, (311/500)⟩, ⟨248, true, (416903/1000000)⟩, ⟨279, false, (80181/250000)⟩, ⟨237, false, (423881/1000000)⟩, ⟨237, true, (67853/200000)⟩, ⟨45, true, (12837/40000)⟩, ⟨37, true, (1797/5000)⟩, ⟨356, false, (12537/31250)⟩, ⟨35, true, (199031/250000)⟩, ⟨25, true, (325211/1000000)⟩, ⟨239, true, (706517/1000000)⟩, ⟨39, true, (46653/62500)⟩, ⟨678, false, (238629/1000000)⟩, ⟨278, false, (230177/500000)⟩, ⟨247, false, (72467/250000)⟩, ⟨78, false, (321417/1000000)⟩, ⟨67, false, (23539/125000)⟩, ⟨689, false, (561859/1000000)⟩, ⟨269, false, (334391/1000000)⟩, ⟨567, true, (65183/500000)⟩, ⟨67, true, (73299/500000)⟩, ⟨56, true, (382311/1000000)⟩, ⟨378, true, (97927/500000)⟩, ⟨678, true, (42877/250000)⟩, ⟨278, true, (93247/250000)⟩, ⟨267, true, (106667/1000000)⟩, ⟨456, true, (1213/6250)⟩, ⟨256, false, (109191/500000)⟩, ⟨69, false, (433219/1000000)⟩, ⟨56, false, (212037/500000)⟩, ⟨46, false, (91811/250000)⟩, ⟨357, false, (433001/1000000)⟩, ⟨478, true, (102439/500000)⟩, ⟨369, true, (152901/500000)⟩, ⟨359, true, (74531/250000)⟩, ⟨59, true, (36123/125000)⟩, ⟨38, true, (65711/200000)⟩, ⟨789, true, (161719/1000000)⟩, ⟨589, true, (197737/1000000)⟩, ⟨345, true, (28671/200000)⟩, ⟨129, true, (121779/1000000)⟩, ⟨29, true, (5969/50000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (10441985549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 43, 45, 46, 52, 53, 57, 63, 66, 69, 74, 79, 80, 81, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [25, 50, 39], ⟨689, true, (426227/1000000)⟩⟩, ⟨.polynomial 101, [65, 60, 12, 9, 50], ⟨27, true, (71609/500000)⟩⟩, ⟨.polynomial 70, [63, 39, 15, 25, 51], ⟨69, true, (356249/1000000)⟩⟩, ⟨.polynomial 102, [65, 5, 46, 6, 47], ⟨24, true, (254773/1000000)⟩⟩, ⟨.polynomial 71, [67, 5, 66, 46, 49], ⟨29, true, (127501/1000000)⟩⟩, ⟨.polynomial 103, [3, 60, 67, 32, 20], ⟨26, true, (46789/500000)⟩⟩, ⟨.polynomial 104, [22, 35, 63, 62, 33], ⟨245, false, (51237/100000)⟩⟩, ⟨.polynomial 11, [17, 42, 68, 43, 55], ⟨356, true, (325931/1000000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (325931/1000000)⟩, ⟨245, false, (51237/100000)⟩, ⟨26, true, (46789/500000)⟩, ⟨29, true, (127501/1000000)⟩, ⟨24, true, (254773/1000000)⟩, ⟨69, true, (356249/1000000)⟩, ⟨27, true, (71609/500000)⟩, ⟨689, true, (426227/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 105, [11, 59, 10, 60, 1], ⟨489, true, (18857/100000)⟩⟩, ⟨.polynomial 106, [19, 30, 68, 1, 40], ⟨357, true, (39527/125000)⟩⟩, ⟨.polynomial 107, [4, 38, 33, 67, 39], ⟨46, true, (9839/40000)⟩⟩, ⟨.polynomial 108, [33, 66, 69, 38, 25], ⟨26, true, (6169/62500)⟩⟩, ⟨.polynomial 109, [0, 62, 9, 39, 30], ⟨269, true, (125269/500000)⟩⟩, ⟨.polynomial 110, [71, 0, 10, 68, 32], ⟨26, true, (25109/250000)⟩⟩, ⟨.polynomial 111, [32, 23, 75, 35, 37], ⟨367, false, (20737/125000)⟩⟩, ⟨.polynomial 74, [76, 15, 38, 50, 24], ⟨69, true, (385903/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (385903/1000000)⟩, ⟨367, false, (20737/125000)⟩, ⟨26, true, (25109/250000)⟩, ⟨269, true, (125269/500000)⟩, ⟨26, true, (6169/62500)⟩, ⟨46, true, (9839/40000)⟩, ⟨357, true, (39527/125000)⟩, ⟨489, true, (18857/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 74, [46, 25, 77, 16, 39], ⟨369, false, (177727/500000)⟩⟩, ⟨.polynomial 112, [78, 67, 39, 52, 47], ⟨367, true, (24689/200000)⟩⟩, ⟨.polynomial 13, [79, 17, 76, 53, 48], ⟨368, true, (78573/500000)⟩⟩, ⟨.polynomial 113, [46, 0, 74, 1, 33], ⟨236, true, (118353/1000000)⟩⟩, ⟨.polynomial 114, [0, 70, 47, 55, 5], ⟨269, true, (26297/100000)⟩⟩, ⟨.polynomial 115, [76, 56, 0, 2, 40], ⟨236, true, (62083/500000)⟩⟩, ⟨.polynomial 14, [30, 78, 81, 28, 55], ⟨27, true, (150059/1000000)⟩⟩, ⟨.polynomial 116, [0, 57, 83, 49, 40], ⟨247, true, (50893/250000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (50893/250000)⟩, ⟨27, true, (150059/1000000)⟩, ⟨236, true, (62083/500000)⟩, ⟨269, true, (26297/100000)⟩, ⟨236, true, (118353/1000000)⟩, ⟨368, true, (78573/500000)⟩, ⟨367, true, (24689/200000)⟩, ⟨369, false, (177727/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [30, 74, 51, 77, 9], ⟨279, true, (49997/200000)⟩⟩, ⟨.polynomial 117, [51, 78, 0, 49, 30], ⟨789, true, (197339/1000000)⟩⟩, ⟨.polynomial 118, [53, 0, 52, 76, 30], ⟨678, true, (86893/500000)⟩⟩, ⟨.polynomial 119, [17, 77, 80, 48, 12], ⟨579, true, (5007/20000)⟩⟩, ⟨.polynomial 76, [41, 78, 12, 81, 11], ⟨79, true, (59253/200000)⟩⟩, ⟨.polynomial 18, [41, 79, 8, 82, 12], ⟨279, true, (253653/1000000)⟩⟩, ⟨.polynomial 77, [33, 43, 21, 94, 32, 68, 74], ⟨34, true, (152053/250000)⟩⟩, ⟨.polynomial 120, [81, 0, 84, 20, 66, 91, 16], ⟨49, true, (16257/25000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (16257/25000)⟩, ⟨34, true, (152053/250000)⟩, ⟨279, true, (253653/1000000)⟩, ⟨79, true, (59253/200000)⟩, ⟨579, true, (5007/20000)⟩, ⟨678, true, (86893/500000)⟩, ⟨789, true, (197339/1000000)⟩, ⟨279, true, (49997/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨49, true, (16257/25000)⟩, ⟨279, true, (253653/1000000)⟩, ⟨79, true, (59253/200000)⟩, ⟨579, true, (5007/20000)⟩, ⟨678, true, (86893/500000)⟩, ⟨247, true, (50893/250000)⟩, ⟨27, true, (150059/1000000)⟩, ⟨236, true, (62083/500000)⟩, ⟨269, true, (26297/100000)⟩, ⟨368, true, (78573/500000)⟩, ⟨69, true, (385903/1000000)⟩, ⟨367, false, (20737/125000)⟩, ⟨26, true, (25109/250000)⟩, ⟨489, true, (18857/100000)⟩, ⟨29, true, (127501/1000000)⟩, ⟨24, true, (254773/1000000)⟩, ⟨289, true, (154163/200000)⟩, ⟨248, true, (416903/1000000)⟩, ⟨279, false, (80181/250000)⟩, ⟨45, true, (12837/40000)⟩, ⟨37, true, (1797/5000)⟩, ⟨356, false, (12537/31250)⟩, ⟨35, true, (199031/250000)⟩, ⟨239, true, (706517/1000000)⟩, ⟨39, true, (46653/62500)⟩, ⟨247, false, (72467/250000)⟩, ⟨78, false, (321417/1000000)⟩, ⟨269, false, (334391/1000000)⟩, ⟨56, true, (382311/1000000)⟩, ⟨278, true, (93247/250000)⟩, ⟨267, true, (106667/1000000)⟩, ⟨256, false, (109191/500000)⟩, ⟨69, false, (433219/1000000)⟩, ⟨46, false, (91811/250000)⟩, ⟨369, true, (152901/500000)⟩, ⟨38, true, (65711/200000)⟩, ⟨589, true, (197737/1000000)⟩, ⟨345, true, (28671/200000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 2, 3, 4, 5, 8, 9, 10, 11, 13, 16, 17, 18, 23, 27, 28, 33, 35, 36, 39, 40, 41, 42, 44, 45, 48, 49, 52, 55, 58, 59, 61, 62, 64, 67, 70, 72, 73, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [37, 51, 45, 54, 47, 28, 33], ⟨358, true, (156669/1000000)⟩⟩, ⟨.polynomial 78, [18, 3, 14, 7, 17, 54, 27], ⟨249, true, (347673/500000)⟩⟩, ⟨.polynomial 78, [19, 4, 15, 8, 18, 55, 41], ⟨78, true, (63747/250000)⟩⟩, ⟨.polynomial 93, [48, 23, 2, 56, 50, 55, 29], ⟨345, true, (17623/100000)⟩⟩, ⟨.polynomial 121, [47, 39, 50, 55, 38, 1, 15], ⟨89, true, (176587/250000)⟩⟩, ⟨.polynomial 122, [59, 3, 39, 20, 29, 55, 37], ⟨234, true, (61169/125000)⟩⟩, ⟨.polynomial 123, [49, 0, 52, 56, 40, 11, 17], ⟨249, true, (701713/1000000)⟩⟩, ⟨.polynomial 124, [20, 19, 2, 57, 7, 55, 34], ⟨48, true, (433939/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (433939/1000000)⟩, ⟨249, true, (701713/1000000)⟩, ⟨234, true, (61169/125000)⟩, ⟨89, true, (176587/250000)⟩, ⟨345, true, (17623/100000)⟩, ⟨78, true, (63747/250000)⟩, ⟨249, true, (347673/500000)⟩, ⟨358, true, (156669/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [53, 16, 44, 58, 52, 56, 39], ⟨489, true, (235801/1000000)⟩⟩, ⟨.polynomial 125, [28, 38, 54, 15, 1, 58, 34], ⟨58, true, (300159/500000)⟩⟩, ⟨.polynomial 126, [57, 24, 2, 33, 45, 3, 48], ⟨34, true, (39147/62500)⟩⟩, ⟨.polynomial 82, [28, 45, 2, 18, 4, 20, 49], ⟨346, true, (304667/1000000)⟩⟩, ⟨.polynomial 127, [66, 56, 46, 31, 22, 8, 53], ⟨456, true, (105043/500000)⟩⟩, ⟨.polynomial 83, [2, 16, 9, 15, 32, 59, 55], ⟨479, true, (136261/500000)⟩⟩, ⟨.polynomial 34, [36, 57, 42, 60, 68, 17, 35], ⟨79, true, (82803/250000)⟩⟩, ⟨.polynomial 95, [14, 0, 5, 61, 50, 18, 57], ⟨789, true, (216743/1000000)⟩⟩]
def state42 : List Endpoint := [⟨789, true, (216743/1000000)⟩, ⟨79, true, (82803/250000)⟩, ⟨479, true, (136261/500000)⟩, ⟨456, true, (105043/500000)⟩, ⟨346, true, (304667/1000000)⟩, ⟨34, true, (39147/62500)⟩, ⟨58, true, (300159/500000)⟩, ⟨489, true, (235801/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨789, true, (216743/1000000)⟩, ⟨79, true, (82803/250000)⟩, ⟨479, true, (136261/500000)⟩, ⟨456, true, (105043/500000)⟩, ⟨346, true, (304667/1000000)⟩, ⟨345, true, (17623/100000)⟩, ⟨279, true, (253653/1000000)⟩, ⟨579, true, (5007/20000)⟩, ⟨678, true, (86893/500000)⟩, ⟨26, true, (25109/250000)⟩, ⟨248, true, (416903/1000000)⟩, ⟨279, false, (80181/250000)⟩, ⟨356, false, (12537/31250)⟩, ⟨267, true, (106667/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 12, 17, 19, 20, 28, 33, 34, 37, 46, 54, 56, 59, 62, 64, 66, 67, 69] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 128, [19, 0, 18, 2, 10, 16, 11], ⟨468, true, (6569/25000)⟩⟩, ⟨.polynomial 129, [6, 17, 4, 18, 5, 8, 13], ⟨479, true, (139837/500000)⟩⟩, ⟨.polynomial 130, [11, 22, 20], ⟨28, true, (71609/250000)⟩⟩, ⟨.polynomial 45, [22, 21, 2], ⟨248, true, (11219/25000)⟩⟩, ⟨.polynomial 131, [17, 22, 12], ⟨278, true, (373453/1000000)⟩⟩, ⟨.polynomial 97, [11, 19, 5], ⟨278, false, (406099/1000000)⟩⟩, ⟨.polynomial 97, [1, 12, 6], ⟨289, true, (843849/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [22, 5, 8, 28, 4, 3, 0], ⟨278, true, (414233/1000000)⟩⟩]
def state43 : List Endpoint := [⟨278, true, (414233/1000000)⟩, ⟨289, true, (843849/1000000)⟩, ⟨278, false, (406099/1000000)⟩, ⟨278, true, (373453/1000000)⟩, ⟨248, true, (11219/25000)⟩, ⟨28, true, (71609/250000)⟩, ⟨479, true, (139837/500000)⟩, ⟨468, true, (6569/25000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  exact false_of_endpoints (index := areaIndex (2,7,8))
    (l := 0) (u := 2) (low := (414233/1000000)) (high := (406099/1000000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmmpmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmm
