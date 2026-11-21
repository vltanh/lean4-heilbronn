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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpm

/-! The scalar contradiction of the BC/FS route Rmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-92378782453/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1202057/62500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3751650603/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((3555535199/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-854819249/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((92413101439/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7315196853/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-16168478193/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2493779689/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11585670871/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨569, false, (589501521387/1000000000000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨16, false, (20836151193/50000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨36, false, (182016849129/500000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (60421409537/200000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (589501521387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((589501521387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (412271598817/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((412271598817/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (10100380259/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((10100380259/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (534895004283/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((534895004283/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (659469098883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((659469098883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (752469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((752469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (657333591861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((657333591861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (236824325133/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((236824325133/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (75283/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((75283/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20836151193/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20836151193/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109552761443/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109552761443/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (255762225313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((255762225313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65947832717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65947832717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (74999/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((74999/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (832004228653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((832004228653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (182016849129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((182016849129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65947832717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65947832717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102755637061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102755637061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (464820785251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-464820785251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (465104995717/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-465104995717/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (30275012761/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-30275012761/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (498784113301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-498784113301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (60421409537/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-60421409537/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (16442231803/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-16442231803/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (1,[123, 346]), (-1,[236, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (7,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(1,[167, 58]), (-1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(-1,[48, 178]), (-1,[18, 478]), (1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(1,[14, 367]), (-1,[147, 36]), (-1,[17, 346]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 3 1 6
def clause : Clause := [[(-1,[13, 567]), (-1,[136, 57]), (1,[16, 357]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 53, 24], ⟨67, false, (13021/40000)⟩⟩, ⟨.polynomial 1, [8, 47, 44], ⟨346, false, (235667/500000)⟩⟩, ⟨.polynomial 2, [61, 50, 60, 53, 18], ⟨15, true, (2719/25000)⟩⟩, ⟨.polynomial 3, [62, 50, 60, 57, 14], ⟨36, true, (6453/62500)⟩⟩, ⟨.polynomial 4, [68, 39, 63, 49, 10], ⟨38, true, (97267/1000000)⟩⟩, ⟨.polynomial 5, [64, 42, 0, 44, 25], ⟨358, true, (46593/500000)⟩⟩, ⟨.polynomial 6, [66, 40, 2, 44, 24], ⟨346, true, (5771/50000)⟩⟩, ⟨.polynomial 7, [66, 41, 3, 43, 25], ⟨356, true, (2133/12500)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (2133/12500)⟩, ⟨346, true, (5771/50000)⟩, ⟨358, true, (46593/500000)⟩, ⟨38, true, (97267/1000000)⟩, ⟨36, true, (6453/62500)⟩, ⟨15, true, (2719/25000)⟩, ⟨346, false, (235667/500000)⟩, ⟨67, false, (13021/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 41, 45, 42, 6], ⟨138, true, (2753/25000)⟩⟩, ⟨.polynomial 9, [63, 3, 61, 1, 28], ⟨568, true, (82433/500000)⟩⟩, ⟨.polynomial 10, [63, 0, 62, 34, 22], ⟨578, true, (156149/1000000)⟩⟩, ⟨.polynomial 11, [69, 43, 8, 49, 15], ⟨14, true, (36651/250000)⟩⟩, ⟨.polynomial 12, [7, 42, 64, 49, 26], ⟨358, true, (49059/500000)⟩⟩, ⟨.polynomial 13, [51, 67, 47, 69, 6, 10, 32], ⟨146, true, (96041/500000)⟩⟩, ⟨.polynomial 14, [58, 61, 0, 75, 57, 63, 28], ⟨126, true, (24053/200000)⟩⟩, ⟨.polynomial 15, [53, 62, 1, 10, 49, 70, 24], ⟨346, true, (116739/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (116739/1000000)⟩, ⟨126, true, (24053/200000)⟩, ⟨146, true, (96041/500000)⟩, ⟨358, true, (49059/500000)⟩, ⟨14, true, (36651/250000)⟩, ⟨578, true, (156149/1000000)⟩, ⟨568, true, (82433/500000)⟩, ⟨138, true, (2753/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 63, 43, 11, 50, 68, 25], ⟨356, true, (112/625)⟩⟩, ⟨.polynomial 17, [75, 60, 51, 80, 13, 61, 24], ⟨16, true, (3527/25000)⟩⟩, ⟨.polynomial 18, [52, 60, 51, 62, 9, 61, 25], ⟨168, true, (125621/1000000)⟩⟩, ⟨.polynomial 19, [75, 59, 49, 81, 71, 62, 33], ⟨256, true, (26437/200000)⟩⟩, ⟨.polynomial 20, [83, 3, 63, 79, 82, 59, 26], ⟨46, true, (4383/31250)⟩⟩, ⟨.polynomial 21, [65, 4, 6, 60, 64, 57, 27], ⟨146, true, (49013/250000)⟩⟩, ⟨.polynomial 22, [1, 13, 69, 60, 77, 56, 40], ⟨468, true, (64177/500000)⟩⟩, ⟨.polynomial 23, [77, 52, 47, 11, 76, 1, 26], ⟨67, true, (27021/250000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (27021/250000)⟩, ⟨468, true, (64177/500000)⟩, ⟨146, true, (49013/250000)⟩, ⟨46, true, (4383/31250)⟩, ⟨256, true, (26437/200000)⟩, ⟨168, true, (125621/1000000)⟩, ⟨16, true, (3527/25000)⟩, ⟨356, true, (112/625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 52, 73, 55, 76, 53, 25], ⟨47, true, (122011/1000000)⟩⟩, ⟨.polynomial 25, [55, 75, 77, 54, 80, 51, 40], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 26, [22, 5, 10], ⟨34, true, (360243/1000000)⟩⟩, ⟨.polynomial 27, [2, 80, 58], ⟨45, true, (308011/1000000)⟩⟩, ⟨.polynomial 28, [7, 75, 5], ⟨48, true, (36161/100000)⟩⟩, ⟨.polynomial 29, [82, 5, 53], ⟨56, true, (73521/250000)⟩⟩, ⟨.polynomial 30, [12, 77, 11], ⟨18, true, (359701/1000000)⟩⟩, ⟨.polynomial 31, [77, 74, 15], ⟨234, true, (302739/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (302739/1000000)⟩, ⟨18, true, (359701/1000000)⟩, ⟨56, true, (73521/250000)⟩, ⟨48, true, (36161/100000)⟩, ⟨45, true, (308011/1000000)⟩, ⟨34, true, (360243/1000000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (122011/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 12, 15], ⟨235, true, (80877/200000)⟩⟩, ⟨.polynomial 33, [79, 18, 67], ⟨123, true, (61253/200000)⟩⟩, ⟨.polynomial 34, [60, 23, 8], ⟨158, true, (392827/1000000)⟩⟩, ⟨.polynomial 35, [58, 47], ⟨59, true, (139493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 19, 6, 32, 7, 73, 66], ⟨468, true, (36987/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 71, 19, 33, 10, 75], ⟨346, true, (61809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 72, 20, 34, 90, 25, 3], ⟨568, true, (228289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [51, 63, 15, 92, 58, 56], ⟨37, false, (311827/500000)⟩⟩]
def state4 : List Endpoint := [⟨37, false, (311827/500000)⟩, ⟨568, true, (228289/1000000)⟩, ⟨346, true, (61809/500000)⟩, ⟨468, true, (36987/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨158, true, (392827/1000000)⟩, ⟨123, true, (61253/200000)⟩, ⟨235, true, (80877/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, false, (311827/500000)⟩, ⟨568, true, (228289/1000000)⟩, ⟨346, true, (61809/500000)⟩, ⟨468, true, (36987/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨123, true, (61253/200000)⟩, ⟨235, true, (80877/200000)⟩, ⟨234, true, (302739/1000000)⟩, ⟨18, true, (359701/1000000)⟩, ⟨56, true, (73521/250000)⟩, ⟨48, true, (36161/100000)⟩, ⟨45, true, (308011/1000000)⟩, ⟨67, true, (27021/250000)⟩, ⟨46, true, (4383/31250)⟩, ⟨256, true, (26437/200000)⟩, ⟨168, true, (125621/1000000)⟩, ⟨16, true, (3527/25000)⟩, ⟨356, true, (112/625)⟩, ⟨358, true, (49059/500000)⟩, ⟨138, true, (2753/25000)⟩, ⟨38, true, (97267/1000000)⟩, ⟨15, true, (2719/25000)⟩, ⟨67, false, (13021/40000)⟩, ⟨569, false, (589501521387/1000000000000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨16, false, (20836151193/50000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20, 21, 22, 23, 27, 31, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 87, 88, 92, 93, 99, 102, 103, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,1, false⟩, [35, 46, 12, 66, 36, 33], ⟨17, false, (123861/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 47, 13, 67, 11, 51, 4], ⟨478, true, (6073/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [37, 48, 14, 68, 67, 3], ⟨578, true, (524/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [37, 4, 66, 12, 70, 23], ⟨36, true, (2657/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 5, 67, 13, 74, 10, 66], ⟨236, true, (63021/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [35, 7, 65, 0, 10, 66], ⟨126, true, (138971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [36, 8, 66, 1, 36], ⟨346, false, (109573/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [37, 9, 67, 2, 66, 62, 59], ⟨156, true, (77439/250000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (77439/250000)⟩, ⟨346, false, (109573/250000)⟩, ⟨126, true, (138971/1000000)⟩, ⟨236, true, (63021/500000)⟩, ⟨36, true, (2657/25000)⟩, ⟨578, true, (524/3125)⟩, ⟨478, true, (6073/40000)⟩, ⟨17, false, (123861/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [36, 62, 2, 3, 15, 65], ⟨346, true, (65793/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 57, 58, 60, 22, 18, 25], ⟨67, true, (20893/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [36, 58, 59, 61, 20, 75, 18], ⟨78, true, (104539/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [37, 59, 60, 62, 71, 25, 5], ⟨267, true, (21561/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 60, 61, 63, 3, 29, 66], ⟨367, true, (14337/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [39, 61, 62, 64, 69, 31, 32], ⟨378, true, (48433/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [37, 57, 58, 60, 35, 30, 78], ⟨17, true, (103071/1000000)⟩⟩, ⟨.polynomial 36, [11, 31, 69], ⟨13, true, (8509/25000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (8509/25000)⟩, ⟨17, true, (103071/1000000)⟩, ⟨378, true, (48433/500000)⟩, ⟨367, true, (14337/125000)⟩, ⟨267, true, (21561/200000)⟩, ⟨78, true, (104539/250000)⟩, ⟨67, true, (20893/125000)⟩, ⟨346, true, (65793/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [29, 79, 19], ⟨48, true, (95301/250000)⟩⟩, ⟨.polynomial 0, [83, 7, 63], ⟨56, true, (44143/125000)⟩⟩, ⟨.polynomial 38, [52, 0, 19], ⟨68, false, (29499/100000)⟩⟩, ⟨.polynomial 38, [53, 1, 82], ⟨568, false, (430279/1000000)⟩⟩, ⟨.polynomial 1, [15, 80, 11], ⟨234, true, (87657/250000)⟩⟩, ⟨.polynomial 39, [16, 15, 75], ⟨123, true, (358013/1000000)⟩⟩, ⟨.polynomial 40, [17, 10, 9], ⟨237, true, (348543/1000000)⟩⟩, ⟨.polynomial 2, [90, 87, 7, 27, 62], ⟨15, true, (67319/500000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (67319/500000)⟩, ⟨237, true, (348543/1000000)⟩, ⟨123, true, (358013/1000000)⟩, ⟨234, true, (87657/250000)⟩, ⟨568, false, (430279/1000000)⟩, ⟨68, false, (29499/100000)⟩, ⟨56, true, (44143/125000)⟩, ⟨48, true, (95301/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [2, 84, 19, 85, 54], ⟨126, true, (36573/250000)⟩⟩, ⟨.polynomial 4, [95, 43, 92, 87, 54], ⟨38, true, (979/10000)⟩⟩, ⟨.polynomial 42, [5, 80, 21, 83, 54], ⟨346, true, (6917/50000)⟩⟩, ⟨.polynomial 8, [84, 80, 83, 81, 20], ⟨138, true, (59211/500000)⟩⟩, ⟨.polynomial 43, [10, 81, 91, 45, 8], ⟨36, true, (5753/50000)⟩⟩, ⟨.polynomial 44, [11, 44, 92, 21, 9], ⟨16, true, (170051/1000000)⟩⟩, ⟨.polynomial 12, [4, 80, 95, 86, 67], ⟨358, true, (24549/250000)⟩⟩, ⟨.polynomial 45, [85, 96, 84, 7, 3, 13, 72], ⟨168, true, (135711/1000000)⟩⟩]
def state8 : List Endpoint := [⟨168, true, (135711/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨16, true, (170051/1000000)⟩, ⟨36, true, (5753/50000)⟩, ⟨138, true, (59211/500000)⟩, ⟨346, true, (6917/50000)⟩, ⟨38, true, (979/10000)⟩, ⟨126, true, (36573/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [87, 95, 24, 6, 86, 97, 64], ⟨356, true, (36687/200000)⟩⟩, ⟨.polynomial 46, [91, 101, 44, 28, 100, 93, 75], ⟨256, true, (17471/125000)⟩⟩, ⟨.polynomial 20, [103, 1, 94, 101, 102, 92, 63], ⟨46, true, (141181/1000000)⟩⟩, ⟨.polynomial 24, [11, 33, 43, 86, 100, 84, 59], ⟨47, true, (143637/1000000)⟩⟩, ⟨.polynomial 25, [86, 21, 101, 85, 19, 84, 74], ⟨178, true, (15881/100000)⟩⟩, ⟨.polynomial 47, [78, 19, 4], ⟨36, false, (16971/50000)⟩⟩, ⟨.polynomial 48, [9, 8, 92], ⟨13, true, (378111/1000000)⟩⟩, ⟨.polynomial 27, [3, 105, 90], ⟨45, true, (329637/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (329637/1000000)⟩, ⟨13, true, (378111/1000000)⟩, ⟨36, false, (16971/50000)⟩, ⟨178, true, (15881/100000)⟩, ⟨47, true, (143637/1000000)⟩, ⟨46, true, (141181/1000000)⟩, ⟨256, true, (17471/125000)⟩, ⟨356, true, (36687/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨45, true, (329637/1000000)⟩, ⟨13, true, (378111/1000000)⟩, ⟨36, false, (16971/50000)⟩, ⟨178, true, (15881/100000)⟩, ⟨46, true, (141181/1000000)⟩, ⟨256, true, (17471/125000)⟩, ⟨356, true, (36687/200000)⟩, ⟨168, true, (135711/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨16, true, (170051/1000000)⟩, ⟨36, true, (5753/50000)⟩, ⟨138, true, (59211/500000)⟩, ⟨346, true, (6917/50000)⟩, ⟨126, true, (36573/250000)⟩, ⟨15, true, (67319/500000)⟩, ⟨237, true, (348543/1000000)⟩, ⟨68, false, (29499/100000)⟩, ⟨56, true, (44143/125000)⟩, ⟨378, true, (48433/500000)⟩, ⟨367, true, (14337/125000)⟩, ⟨78, true, (104539/250000)⟩, ⟨67, true, (20893/125000)⟩, ⟨236, true, (63021/500000)⟩, ⟨578, true, (524/3125)⟩, ⟨478, true, (6073/40000)⟩, ⟨17, false, (123861/250000)⟩, ⟨37, false, (311827/500000)⟩, ⟨468, true, (36987/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 26, 27, 29, 30, 35, 37, 38, 39, 40, 43, 44, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [4, 65, 27], ⟨48, true, (382129/1000000)⟩⟩, ⟨.polynomial 30, [10, 66, 8], ⟨18, true, (199381/500000)⟩⟩, ⟨.polynomial 31, [24, 64, 14], ⟨234, true, (178691/500000)⟩⟩, ⟨.polynomial 32, [25, 8, 9], ⟨235, true, (89849/200000)⟩⟩, ⟨.polynomial 33, [26, 17, 60], ⟨123, true, (182667/500000)⟩⟩, ⟨.polynomial 34, [55, 28, 8], ⟨158, true, (41949/100000)⟩⟩, ⟨.polynomial 49, [15, 35], ⟨17, true, (115939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [52, 13, 24, 17, 8, 21], ⟨16, true, (170113/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (170113/1000000)⟩, ⟨17, true, (115939/1000000)⟩, ⟨158, true, (41949/100000)⟩, ⟨123, true, (182667/500000)⟩, ⟨235, true, (89849/200000)⟩, ⟨234, true, (178691/500000)⟩, ⟨18, true, (199381/500000)⟩, ⟨48, true, (382129/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 64, 0, 18, 75, 16, 2], ⟨568, true, (238273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 65, 1, 19, 29, 27, 12], ⟨678, true, (152981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 29, 31, 20, 9, 68, 34], ⟨468, true, (78513/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [51, 59, 32, 79, 56, 13], ⟨37, false, (619179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [52, 60, 33, 80, 51, 28], ⟨78, false, (611371/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 61, 34, 81, 12, 65, 2], ⟨478, true, (78603/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 62, 35, 82, 81, 5], ⟨578, true, (21187/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [54, 6, 80, 32, 29, 13], ⟨16, true, (174963/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (174963/1000000)⟩, ⟨578, true, (21187/125000)⟩, ⟨478, true, (78603/500000)⟩, ⟨78, false, (611371/1000000)⟩, ⟨37, false, (619179/1000000)⟩, ⟨468, true, (78513/500000)⟩, ⟨678, true, (152981/1000000)⟩, ⟨568, true, (238273/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [55, 7, 81, 33, 61, 24], ⟨356, false, (48813/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 7, 82, 38, 89, 32, 81], ⟨236, true, (4121/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [54, 30, 80, 0, 13, 81], ⟨126, true, (18969/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [55, 31, 81, 1, 80, 76, 73], ⟨156, true, (19393/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [54, 76, 1, 2, 17, 79], ⟨346, true, (35851/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 71, 72, 74, 25, 38, 5], ⟨67, true, (183907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 72, 73, 75, 21, 89, 20], ⟨78, true, (109811/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 73, 74, 76, 20, 19, 18], ⟨237, true, (23421/62500)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (23421/62500)⟩, ⟨78, true, (109811/250000)⟩, ⟨67, true, (183907/1000000)⟩, ⟨346, true, (35851/250000)⟩, ⟨156, true, (19393/62500)⟩, ⟨126, true, (18969/125000)⟩, ⟨236, true, (4121/31250)⟩, ⟨356, false, (48813/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 74, 75, 77, 3, 30, 80], ⟨367, true, (117487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [57, 75, 76, 78, 83, 33, 36], ⟨378, true, (98323/1000000)⟩⟩, ⟨.polynomial 36, [36, 10, 82], ⟨13, true, (383023/1000000)⟩⟩, ⟨.polynomial 50, [15, 5, 2], ⟨36, false, (63557/200000)⟩⟩, ⟨.polynomial 37, [32, 93, 17], ⟨48, true, (391207/1000000)⟩⟩, ⟨.polynomial 0, [97, 7, 77], ⟨56, true, (369907/1000000)⟩⟩, ⟨.polynomial 38, [69, 0, 95], ⟨568, false, (103379/250000)⟩⟩, ⟨.polynomial 51, [99, 8, 16], ⟨58, true, (35087/50000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (35087/50000)⟩, ⟨568, false, (103379/250000)⟩, ⟨56, true, (369907/1000000)⟩, ⟨48, true, (391207/1000000)⟩, ⟨36, false, (63557/200000)⟩, ⟨13, true, (383023/1000000)⟩, ⟨378, true, (98323/1000000)⟩, ⟨367, true, (117487/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨58, true, (35087/50000)⟩, ⟨568, false, (103379/250000)⟩, ⟨56, true, (369907/1000000)⟩, ⟨48, true, (391207/1000000)⟩, ⟨36, false, (63557/200000)⟩, ⟨13, true, (383023/1000000)⟩, ⟨378, true, (98323/1000000)⟩, ⟨367, true, (117487/1000000)⟩, ⟨237, true, (23421/62500)⟩, ⟨78, true, (109811/250000)⟩, ⟨67, true, (183907/1000000)⟩, ⟨346, true, (35851/250000)⟩, ⟨156, true, (19393/62500)⟩, ⟨126, true, (18969/125000)⟩, ⟨236, true, (4121/31250)⟩, ⟨356, false, (48813/125000)⟩, ⟨16, true, (174963/1000000)⟩, ⟨478, true, (78603/500000)⟩, ⟨37, false, (619179/1000000)⟩, ⟨468, true, (78513/500000)⟩, ⟨568, true, (238273/1000000)⟩, ⟨17, true, (115939/1000000)⟩, ⟨45, true, (329637/1000000)⟩, ⟨356, true, (36687/200000)⟩, ⟨168, true, (135711/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 25, 32, 38, 39, 40, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 52, [16, 64, 24], ⟨18, true, (201837/500000)⟩⟩, ⟨.polynomial 1, [15, 62, 12], ⟨234, true, (92069/250000)⟩⟩, ⟨.polynomial 39, [16, 15, 57], ⟨123, true, (23539/62500)⟩⟩, ⟨.polynomial 2, [70, 68, 8, 30, 45], ⟨15, true, (141791/1000000)⟩⟩, ⟨.polynomial 41, [1, 65, 18, 66, 39], ⟨126, true, (153349/1000000)⟩⟩, ⟨.polynomial 4, [75, 30, 72, 68, 39], ⟨38, true, (97909/1000000)⟩⟩, ⟨.polynomial 42, [4, 61, 20, 64, 39], ⟨346, true, (7247/50000)⟩⟩, ⟨.polynomial 53, [63, 61, 32, 62, 22], ⟨138, true, (33521/250000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (33521/250000)⟩, ⟨346, true, (7247/50000)⟩, ⟨38, true, (97909/1000000)⟩, ⟨126, true, (153349/1000000)⟩, ⟨15, true, (141791/1000000)⟩, ⟨123, true, (23539/62500)⟩, ⟨234, true, (92069/250000)⟩, ⟨18, true, (201837/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [74, 28, 8, 55, 47], ⟨578, true, (170903/1000000)⟩⟩, ⟨.polynomial 43, [11, 63, 73, 32, 10], ⟨36, true, (62223/500000)⟩⟩, ⟨.polynomial 44, [12, 34, 74, 22, 11], ⟨16, true, (191183/1000000)⟩⟩, ⟨.polynomial 12, [5, 62, 11, 68, 51], ⟨358, true, (99157/1000000)⟩⟩, ⟨.polynomial 45, [67, 12, 66, 8, 4, 14, 56], ⟨168, true, (36543/250000)⟩⟩, ⟨.polynomial 16, [69, 77, 25, 7, 68, 13, 50], ⟨356, true, (11529/62500)⟩⟩, ⟨.polynomial 46, [73, 82, 36, 28, 81, 75, 59], ⟨256, true, (72711/500000)⟩⟩, ⟨.polynomial 54, [84, 70, 76, 20, 83, 73, 48], ⟨46, true, (17849/125000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (17849/125000)⟩, ⟨256, true, (72711/500000)⟩, ⟨356, true, (11529/62500)⟩, ⟨168, true, (36543/250000)⟩, ⟨358, true, (99157/1000000)⟩, ⟨16, true, (191183/1000000)⟩, ⟨36, true, (62223/500000)⟩, ⟨578, true, (170903/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [18, 8, 80, 72, 16, 71, 59], ⟨568, true, (239717/1000000)⟩⟩, ⟨.polynomial 24, [13, 34, 16, 69, 17, 67, 46], ⟨47, true, (4741/31250)⟩⟩, ⟨.polynomial 25, [69, 39, 18, 68, 21, 67, 59], ⟨178, true, (20367/125000)⟩⟩, ⟨.polynomial 26, [9, 3, 12], ⟨34, true, (206089/500000)⟩⟩, ⟨.polynomial 48, [10, 9, 75], ⟨13, true, (408629/1000000)⟩⟩, ⟨.polynomial 27, [3, 87, 73], ⟨45, true, (21107/62500)⟩⟩, ⟨.polynomial 28, [6, 86, 41], ⟨48, true, (196409/500000)⟩⟩, ⟨.polynomial 56, [25, 61, 6], ⟨68, false, (266799/1000000)⟩⟩]
def state16 : List Endpoint := [⟨68, false, (266799/1000000)⟩, ⟨48, true, (196409/500000)⟩, ⟨45, true, (21107/62500)⟩, ⟨13, true, (408629/1000000)⟩, ⟨34, true, (206089/500000)⟩, ⟨178, true, (20367/125000)⟩, ⟨47, true, (4741/31250)⟩, ⟨568, true, (239717/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 57, [90, 33, 15], ⟨58, true, (703147/1000000)⟩⟩, ⟨.polynomial 30, [14, 89, 12], ⟨18, true, (86071/200000)⟩⟩, ⟨.polynomial 31, [40, 87, 19], ⟨234, true, (92453/250000)⟩⟩, ⟨.polynomial 32, [41, 12, 13], ⟨235, true, (230879/500000)⟩⟩, ⟨.polynomial 33, [42, 23, 83], ⟨123, true, (378221/1000000)⟩⟩, ⟨.polynomial 34, [78, 20, 10], ⟨158, true, (426839/1000000)⟩⟩, ⟨.polynomial 49, [19, 58], ⟨17, true, (130347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 17, 33, 21, 10, 27], ⟨16, true, (96347/500000)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (96347/500000)⟩, ⟨17, true, (130347/1000000)⟩, ⟨158, true, (426839/1000000)⟩, ⟨123, true, (378221/1000000)⟩, ⟨235, true, (230879/500000)⟩, ⟨234, true, (92453/250000)⟩, ⟨18, true, (86071/200000)⟩, ⟨58, true, (703147/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [75, 87, 0, 22, 12, 90], ⟨346, true, (36473/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [76, 88, 1, 23, 100, 89], ⟨356, true, (185581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 89, 2, 24, 12, 93, 87], ⟨456, true, (183387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 90, 3, 25, 10, 23, 5], ⟨568, true, (123083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 91, 4, 26, 45, 42, 17], ⟨678, true, (2478/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [55, 44, 47, 27, 14, 94, 54], ⟨468, true, (162793/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [77, 85, 48, 104, 82, 42], ⟨37, false, (307623/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [78, 86, 49, 105, 77, 15], ⟨78, false, (121249/200000)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (121249/200000)⟩, ⟨37, false, (307623/500000)⟩, ⟨468, true, (162793/1000000)⟩, ⟨678, true, (2478/15625)⟩, ⟨568, true, (123083/500000)⟩, ⟨456, true, (183387/1000000)⟩, ⟨356, true, (185581/1000000)⟩, ⟨346, true, (36473/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨78, false, (121249/200000)⟩, ⟨37, false, (307623/500000)⟩, ⟨468, true, (162793/1000000)⟩, ⟨678, true, (2478/15625)⟩, ⟨568, true, (123083/500000)⟩, ⟨456, true, (183387/1000000)⟩, ⟨356, true, (185581/1000000)⟩, ⟨346, true, (36473/250000)⟩, ⟨16, true, (96347/500000)⟩, ⟨17, true, (130347/1000000)⟩, ⟨123, true, (378221/1000000)⟩, ⟨235, true, (230879/500000)⟩, ⟨234, true, (92453/250000)⟩, ⟨18, true, (86071/200000)⟩, ⟨58, true, (703147/1000000)⟩, ⟨48, true, (196409/500000)⟩, ⟨45, true, (21107/62500)⟩, ⟨13, true, (408629/1000000)⟩, ⟨34, true, (206089/500000)⟩, ⟨47, true, (4741/31250)⟩, ⟨46, true, (17849/125000)⟩, ⟨168, true, (36543/250000)⟩, ⟨358, true, (99157/1000000)⟩, ⟨36, true, (62223/500000)⟩, ⟨15, true, (141791/1000000)⟩, ⟨568, false, (103379/250000)⟩, ⟨56, true, (369907/1000000)⟩, ⟨237, true, (23421/62500)⟩, ⟨67, true, (183907/1000000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 27, 28, 30, 36, 41, 42, 48, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [41, 49, 28, 67, 68, 6], ⟨357, true, (39979/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [42, 50, 29, 68, 17, 6], ⟨457, true, (4737/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 51, 30, 69, 17, 55, 4], ⟨478, true, (80099/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [44, 52, 31, 70, 17, 7], ⟨578, true, (86297/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,6, true⟩, [45, 53, 32, 71, 12, 37], ⟨167, false, (376339/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [46, 54, 33, 72, 70, 30], ⟨678, false, (123123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [46, 10, 71, 32, 30, 19], ⟨16, true, (196683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [47, 11, 72, 33, 53, 29], ⟨356, false, (74293/200000)⟩⟩]
def state19 : List Endpoint := [⟨356, false, (74293/200000)⟩, ⟨16, true, (196683/1000000)⟩, ⟨678, false, (123123/500000)⟩, ⟨167, false, (376339/1000000)⟩, ⟨578, true, (86297/500000)⟩, ⟨478, true, (80099/500000)⟩, ⟨457, true, (4737/50000)⟩, ⟨357, true, (39979/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 11, 73, 36, 79, 35, 72], ⟨236, true, (136219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [47, 16, 71, 0, 19, 72], ⟨126, true, (156873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 17, 72, 1, 71, 67, 64], ⟨156, true, (310561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [47, 67, 1, 2, 23, 70], ⟨346, true, (148223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 63, 64, 10, 30, 80, 29], ⟨37, true, (229431/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 64, 65, 11, 33, 39, 6], ⟨67, true, (11989/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 65, 66, 12, 29, 28, 27], ⟨78, true, (226711/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 66, 67, 13, 27, 26, 25], ⟨237, true, (387287/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (387287/1000000)⟩, ⟨78, true, (226711/500000)⟩, ⟨67, true, (11989/62500)⟩, ⟨37, true, (229431/500000)⟩, ⟨346, true, (148223/1000000)⟩, ⟨156, true, (310561/1000000)⟩, ⟨126, true, (156873/1000000)⟩, ⟨236, true, (136219/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 67, 68, 14, 4, 22, 72], ⟨367, true, (59349/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 68, 69, 15, 19, 21, 38], ⟨678, true, (166447/1000000)⟩⟩, ⟨.polynomial 58, [5, 85, 17], ⟨35, true, (355889/500000)⟩⟩, ⟨.polynomial 36, [42, 12, 75], ⟨13, true, (414129/1000000)⟩⟩, ⟨.polynomial 59, [39, 87, 18], ⟨45, true, (84863/250000)⟩⟩, ⟨.polynomial 37, [41, 86, 23], ⟨48, true, (79717/200000)⟩⟩, ⟨.polynomial 0, [89, 8, 71], ⟨56, true, (11807/31250)⟩⟩, ⟨.polynomial 38, [63, 0, 88], ⟨568, false, (405599/1000000)⟩⟩]
def state21 : List Endpoint := [⟨568, false, (405599/1000000)⟩, ⟨56, true, (11807/31250)⟩, ⟨48, true, (79717/200000)⟩, ⟨45, true, (84863/250000)⟩, ⟨13, true, (414129/1000000)⟩, ⟨35, true, (355889/500000)⟩, ⟨678, true, (166447/1000000)⟩, ⟨367, true, (59349/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [91, 9, 20], ⟨58, true, (89877/125000)⟩⟩, ⟨.polynomial 52, [18, 90, 46], ⟨18, true, (87171/200000)⟩⟩, ⟨.polynomial 60, [26, 12, 8], ⟨68, false, (123987/500000)⟩⟩, ⟨.polynomial 1, [18, 89, 15], ⟨234, true, (188721/500000)⟩⟩, ⟨.polynomial 39, [19, 18, 84], ⟨123, true, (96523/250000)⟩⟩, ⟨.polynomial 2, [10, 95, 9, 59, 73], ⟨15, true, (148993/1000000)⟩⟩, ⟨.polynomial 41, [1, 92, 21, 93, 68], ⟨126, true, (157987/1000000)⟩⟩, ⟨.polynomial 4, [102, 53, 12, 95, 68], ⟨38, true, (4009/40000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (4009/40000)⟩, ⟨126, true, (157987/1000000)⟩, ⟨15, true, (148993/1000000)⟩, ⟨123, true, (96523/250000)⟩, ⟨234, true, (188721/500000)⟩, ⟨68, false, (123987/500000)⟩, ⟨18, true, (87171/200000)⟩, ⟨58, true, (89877/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [13, 88, 55, 89, 77], ⟨356, true, (23511/125000)⟩⟩, ⟨.polynomial 42, [5, 89, 24, 92, 69], ⟨346, true, (149299/1000000)⟩⟩, ⟨.polynomial 53, [91, 89, 56, 90, 26], ⟨138, true, (141197/1000000)⟩⟩, ⟨.polynomial 61, [14, 84, 102, 40, 76], ⟨457, true, (95057/1000000)⟩⟩, ⟨.polynomial 43, [13, 91, 101, 3, 12], ⟨36, true, (64879/500000)⟩⟩, ⟨.polynomial 44, [14, 58, 102, 26, 13], ⟨16, true, (20737/100000)⟩⟩, ⟨.polynomial 62, [25, 87, 105, 21, 69], ⟨357, true, (41251/250000)⟩⟩, ⟨.polynomial 63, [106, 21, 24, 88, 70], ⟨578, true, (177091/1000000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (177091/1000000)⟩, ⟨357, true, (41251/250000)⟩, ⟨16, true, (20737/100000)⟩, ⟨36, true, (64879/500000)⟩, ⟨457, true, (95057/1000000)⟩, ⟨138, true, (141197/1000000)⟩, ⟨346, true, (149299/1000000)⟩, ⟨356, true, (23511/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨578, true, (177091/1000000)⟩, ⟨357, true, (41251/250000)⟩, ⟨16, true, (20737/100000)⟩, ⟨36, true, (64879/500000)⟩, ⟨457, true, (95057/1000000)⟩, ⟨138, true, (141197/1000000)⟩, ⟨346, true, (149299/1000000)⟩, ⟨356, true, (23511/125000)⟩, ⟨38, true, (4009/40000)⟩, ⟨126, true, (157987/1000000)⟩, ⟨15, true, (148993/1000000)⟩, ⟨68, false, (123987/500000)⟩, ⟨18, true, (87171/200000)⟩, ⟨58, true, (89877/125000)⟩, ⟨568, false, (405599/1000000)⟩, ⟨56, true, (11807/31250)⟩, ⟨48, true, (79717/200000)⟩, ⟨45, true, (84863/250000)⟩, ⟨13, true, (414129/1000000)⟩, ⟨35, true, (355889/500000)⟩, ⟨678, true, (166447/1000000)⟩, ⟨367, true, (59349/500000)⟩, ⟨237, true, (387287/1000000)⟩, ⟨78, true, (226711/500000)⟩, ⟨67, true, (11989/62500)⟩, ⟨37, true, (229431/500000)⟩, ⟨236, true, (136219/1000000)⟩, ⟨678, false, (123123/500000)⟩, ⟨167, false, (376339/1000000)⟩, ⟨478, true, (80099/500000)⟩, ⟨37, false, (307623/500000)⟩, ⟨468, true, (162793/1000000)⟩, ⟨17, true, (130347/1000000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 35, 37, 41, 42, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [8, 57, 13, 61, 46], ⟨358, true, (101587/1000000)⟩⟩, ⟨.polynomial 13, [63, 16, 60, 18, 7, 11, 51], ⟨146, true, (262033/1000000)⟩⟩, ⟨.polynomial 45, [61, 15, 60, 12, 7, 17, 52], ⟨168, true, (3061/20000)⟩⟩, ⟨.polynomial 46, [66, 74, 20, 29, 22, 68, 54], ⟨256, true, (150803/1000000)⟩⟩, ⟨.polynomial 54, [76, 63, 69, 22, 75, 66, 44], ⟨46, true, (147179/1000000)⟩⟩, ⟨.polynomial 24, [15, 34, 17, 9, 18, 61, 41], ⟨47, true, (40073/250000)⟩⟩, ⟨.polynomial 25, [63, 38, 19, 62, 22, 61, 53], ⟨178, true, (168201/1000000)⟩⟩, ⟨.polynomial 26, [10, 2, 13], ⟨34, true, (106559/250000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (106559/250000)⟩, ⟨178, true, (168201/1000000)⟩, ⟨47, true, (40073/250000)⟩, ⟨46, true, (147179/1000000)⟩, ⟨256, true, (150803/1000000)⟩, ⟨168, true, (3061/20000)⟩, ⟨146, true, (262033/1000000)⟩, ⟨358, true, (101587/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [33, 78, 9], ⟨35, true, (358433/500000)⟩⟩, ⟨.polynomial 48, [12, 11, 68], ⟨13, true, (26883/62500)⟩⟩, ⟨.polynomial 27, [4, 80, 14], ⟨45, true, (348349/1000000)⟩⟩, ⟨.polynomial 28, [6, 79, 42], ⟨48, true, (100743/250000)⟩⟩, ⟨.polynomial 57, [82, 35, 12], ⟨58, true, (723513/1000000)⟩⟩, ⟨.polynomial 30, [15, 81, 10], ⟨18, true, (22671/50000)⟩⟩, ⟨.polynomial 31, [40, 79, 20], ⟨234, true, (189259/500000)⟩⟩, ⟨.polynomial 32, [41, 11, 22], ⟨235, true, (47511/100000)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (47511/100000)⟩, ⟨234, true, (189259/500000)⟩, ⟨18, true, (22671/50000)⟩, ⟨58, true, (723513/1000000)⟩, ⟨48, true, (100743/250000)⟩, ⟨45, true, (348349/1000000)⟩, ⟨13, true, (26883/62500)⟩, ⟨35, true, (358433/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [42, 25, 75], ⟨123, true, (193603/500000)⟩⟩, ⟨.polynomial 65, [21, 73, 72], ⟨145, true, (281057/1000000)⟩⟩, ⟨.polynomial 34, [73, 18, 11], ⟨158, true, (109573/250000)⟩⟩, ⟨.polynomial 49, [21, 54], ⟨17, true, (141383/1000000)⟩⟩, ⟨.polynomial 66, [47, 48], ⟨178, false, (77911/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [71, 28, 36, 24, 11, 31], ⟨16, true, (103793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [71, 81, 0, 25, 14, 84], ⟨346, true, (151621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [72, 82, 1, 26, 14, 83], ⟨356, true, (3851/20000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (3851/20000)⟩, ⟨346, true, (151621/1000000)⟩, ⟨16, true, (103793/500000)⟩, ⟨178, false, (77911/200000)⟩, ⟨17, true, (141383/1000000)⟩, ⟨158, true, (109573/250000)⟩, ⟨145, true, (281057/1000000)⟩, ⟨123, true, (193603/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 83, 2, 27, 13, 87, 6], ⟨456, true, (9327/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [74, 84, 3, 28, 12, 24, 6], ⟨568, true, (12777/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [56, 47, 50, 29, 14, 87, 55], ⟨468, true, (83487/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [72, 80, 51, 97, 71, 38], ⟨78, false, (602823/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [73, 81, 52, 98, 20, 91, 5], ⟨347, true, (183971/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [74, 82, 53, 99, 20, 5], ⟨357, true, (8267/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [75, 83, 54, 100, 19, 5], ⟨457, true, (97247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [76, 84, 55, 101, 19, 88, 4], ⟨478, true, (32561/200000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (32561/200000)⟩, ⟨457, true, (97247/1000000)⟩, ⟨357, true, (8267/50000)⟩, ⟨347, true, (183971/1000000)⟩, ⟨78, false, (602823/1000000)⟩, ⟨468, true, (83487/500000)⟩, ⟨568, true, (12777/50000)⟩, ⟨456, true, (9327/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [77, 85, 56, 102, 19, 6], ⟨578, true, (178001/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,6, true⟩, [78, 86, 57, 103, 11, 70], ⟨167, false, (5838/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [79, 87, 58, 104, 102, 48], ⟨678, false, (30151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [79, 9, 103, 50, 45, 21], ⟨16, true, (105639/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [80, 10, 104, 51, 86, 35], ⟨356, false, (361609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 57, 105, 61, 110, 59, 104], ⟨236, true, (173/1250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [80, 15, 103, 0, 102, 98, 20], ⟨156, true, (312059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [77, 94, 95, 8, 31, 30, 29], ⟨37, true, (238737/500000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (238737/500000)⟩, ⟨156, true, (312059/1000000)⟩, ⟨236, true, (173/1250)⟩, ⟨356, false, (361609/1000000)⟩, ⟨16, true, (105639/500000)⟩, ⟨678, false, (30151/125000)⟩, ⟨167, false, (5838/15625)⟩, ⟨578, true, (178001/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨37, true, (238737/500000)⟩, ⟨156, true, (312059/1000000)⟩, ⟨236, true, (173/1250)⟩, ⟨356, false, (361609/1000000)⟩, ⟨16, true, (105639/500000)⟩, ⟨678, false, (30151/125000)⟩, ⟨167, false, (5838/15625)⟩, ⟨578, true, (178001/1000000)⟩, ⟨478, true, (32561/200000)⟩, ⟨457, true, (97247/1000000)⟩, ⟨357, true, (8267/50000)⟩, ⟨347, true, (183971/1000000)⟩, ⟨468, true, (83487/500000)⟩, ⟨568, true, (12777/50000)⟩, ⟨456, true, (9327/50000)⟩, ⟨356, true, (3851/20000)⟩, ⟨346, true, (151621/1000000)⟩, ⟨178, false, (77911/200000)⟩, ⟨17, true, (141383/1000000)⟩, ⟨123, true, (193603/500000)⟩, ⟨235, true, (47511/100000)⟩, ⟨234, true, (189259/500000)⟩, ⟨18, true, (22671/50000)⟩, ⟨58, true, (723513/1000000)⟩, ⟨48, true, (100743/250000)⟩, ⟨47, true, (40073/250000)⟩, ⟨46, true, (147179/1000000)⟩, ⟨168, true, (3061/20000)⟩, ⟨146, true, (262033/1000000)⟩, ⟨358, true, (101587/1000000)⟩, ⟨36, true, (64879/500000)⟩, ⟨56, true, (11807/31250)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 34, 35, 37, 38, 39, 43, 55, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 53, 54, 9, 26, 31, 4], ⟨67, true, (198933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 54, 55, 10, 25, 24, 23], ⟨78, true, (233937/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 55, 56, 11, 23, 22, 21], ⟨237, true, (396891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 56, 57, 12, 19, 18, 60], ⟨367, true, (241/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 57, 58, 13, 16, 17, 31], ⟨678, true, (17329/100000)⟩⟩, ⟨.polynomial 67, [35, 31, 21], ⟨34, true, (214279/500000)⟩⟩, ⟨.polynomial 58, [6, 74, 16], ⟨35, true, (367907/500000)⟩⟩, ⟨.polynomial 36, [37, 11, 64], ⟨13, true, (108509/250000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (108509/250000)⟩, ⟨35, true, (367907/500000)⟩, ⟨34, true, (214279/500000)⟩, ⟨678, true, (17329/100000)⟩, ⟨367, true, (241/2000)⟩, ⟨237, true, (396891/1000000)⟩, ⟨78, true, (233937/500000)⟩, ⟨67, true, (198933/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [33, 76, 17], ⟨45, true, (350539/1000000)⟩⟩, ⟨.polynomial 37, [35, 75, 21], ⟨48, true, (407153/1000000)⟩⟩, ⟨.polynomial 0, [78, 9, 61], ⟨56, true, (384933/1000000)⟩⟩, ⟨.polynomial 38, [53, 0, 77], ⟨568, false, (39849/100000)⟩⟩, ⟨.polynomial 51, [80, 10, 19], ⟨58, true, (5911/8000)⟩⟩, ⟨.polynomial 2, [6, 80, 5, 46, 59], ⟨15, true, (77509/500000)⟩⟩, ⟨.polynomial 4, [85, 43, 7, 79, 53], ⟨38, true, (103497/1000000)⟩⟩, ⟨.polynomial 6, [9, 72, 45, 75, 62], ⟨346, true, (37987/250000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (37987/250000)⟩, ⟨38, true, (103497/1000000)⟩, ⟨15, true, (77509/500000)⟩, ⟨58, true, (5911/8000)⟩, ⟨568, false, (39849/100000)⟩, ⟨56, true, (384933/1000000)⟩, ⟨48, true, (407153/1000000)⟩, ⟨45, true, (350539/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [9, 73, 46, 74, 63], ⟨356, true, (97611/500000)⟩⟩, ⟨.polynomial 53, [75, 73, 46, 74, 20], ⟨138, true, (14567/100000)⟩⟩, ⟨.polynomial 61, [9, 69, 86, 32, 61], ⟨457, true, (48823/500000)⟩⟩, ⟨.polynomial 43, [8, 75, 85, 2, 7], ⟨36, true, (135397/1000000)⟩⟩, ⟨.polynomial 44, [9, 47, 86, 21, 8], ⟨16, true, (220671/1000000)⟩⟩, ⟨.polynomial 62, [21, 72, 89, 17, 55], ⟨357, true, (42709/250000)⟩⟩, ⟨.polynomial 68, [40, 30, 20, 76, 39], ⟨47, true, (5337/31250)⟩⟩, ⟨.polynomial 63, [91, 18, 21, 74, 57], ⟨578, true, (7327/40000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (7327/40000)⟩, ⟨47, true, (5337/31250)⟩, ⟨357, true, (42709/250000)⟩, ⟨16, true, (220671/1000000)⟩, ⟨36, true, (135397/1000000)⟩, ⟨457, true, (48823/500000)⟩, ⟨138, true, (14567/100000)⟩, ⟨356, true, (97611/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [9, 79, 11, 83, 68], ⟨358, true, (20891/200000)⟩⟩, ⟨.polynomial 69, [89, 5, 53, 96, 88, 17, 74], ⟨126, true, (160901/1000000)⟩⟩, ⟨.polynomial 70, [86, 94, 80, 19, 37, 12, 71], ⟨137, true, (101597/500000)⟩⟩, ⟨.polynomial 45, [84, 14, 83, 13, 9, 16, 75], ⟨168, true, (15891/100000)⟩⟩, ⟨.polynomial 46, [89, 97, 19, 30, 21, 91, 77], ⟨256, true, (156289/1000000)⟩⟩, ⟨.polynomial 54, [99, 86, 92, 21, 98, 89, 67], ⟨46, true, (74993/500000)⟩⟩, ⟨.polynomial 25, [85, 48, 17, 84, 20, 83, 75], ⟨178, true, (2169/12500)⟩⟩, ⟨.polynomial 26, [11, 1, 15], ⟨34, true, (437331/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (437331/1000000)⟩, ⟨178, true, (2169/12500)⟩, ⟨46, true, (74993/500000)⟩, ⟨256, true, (156289/1000000)⟩, ⟨168, true, (15891/100000)⟩, ⟨137, true, (101597/500000)⟩, ⟨126, true, (160901/1000000)⟩, ⟨358, true, (20891/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨34, true, (437331/1000000)⟩, ⟨178, true, (2169/12500)⟩, ⟨46, true, (74993/500000)⟩, ⟨256, true, (156289/1000000)⟩, ⟨168, true, (15891/100000)⟩, ⟨137, true, (101597/500000)⟩, ⟨126, true, (160901/1000000)⟩, ⟨358, true, (20891/200000)⟩, ⟨578, true, (7327/40000)⟩, ⟨47, true, (5337/31250)⟩, ⟨357, true, (42709/250000)⟩, ⟨16, true, (220671/1000000)⟩, ⟨36, true, (135397/1000000)⟩, ⟨457, true, (48823/500000)⟩, ⟨356, true, (97611/500000)⟩, ⟨346, true, (37987/250000)⟩, ⟨15, true, (77509/500000)⟩, ⟨568, false, (39849/100000)⟩, ⟨56, true, (384933/1000000)⟩, ⟨678, true, (17329/100000)⟩, ⟨367, true, (241/2000)⟩, ⟨237, true, (396891/1000000)⟩, ⟨78, true, (233937/500000)⟩, ⟨67, true, (198933/1000000)⟩, ⟨37, true, (238737/500000)⟩, ⟨236, true, (173/1250)⟩, ⟨678, false, (30151/125000)⟩, ⟨167, false, (5838/15625)⟩, ⟨478, true, (32561/200000)⟩, ⟨468, true, (83487/500000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 27, 28, 29, 30, 31, 32, 34, 37, 38, 40, 44, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [24, 63, 10], ⟨35, true, (74131/100000)⟩⟩, ⟨.polynomial 64, [46, 64, 11], ⟨37, false, (612163/1000000)⟩⟩, ⟨.polynomial 48, [14, 13, 56], ⟨13, true, (112267/250000)⟩⟩, ⟨.polynomial 27, [12, 66, 16], ⟨45, true, (36143/100000)⟩⟩, ⟨.polynomial 28, [6, 65, 33], ⟨48, true, (10249/25000)⟩⟩, ⟨.polynomial 57, [68, 44, 13], ⟨78, false, (75031/125000)⟩⟩, ⟨.polynomial 57, [69, 28, 14], ⟨58, true, (744049/1000000)⟩⟩, ⟨.polynomial 30, [18, 68, 11], ⟨18, true, (472581/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (472581/1000000)⟩, ⟨58, true, (744049/1000000)⟩, ⟨78, false, (75031/125000)⟩, ⟨48, true, (10249/25000)⟩, ⟨45, true, (36143/100000)⟩, ⟨13, true, (112267/250000)⟩, ⟨37, false, (612163/1000000)⟩, ⟨35, true, (74131/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [31, 2, 27], ⟨68, false, (9121/40000)⟩⟩, ⟨.polynomial 31, [34, 68, 24], ⟨234, true, (95837/250000)⟩⟩, ⟨.polynomial 32, [35, 13, 24], ⟨235, true, (489911/1000000)⟩⟩, ⟨.polynomial 33, [36, 17, 65], ⟨123, true, (392301/1000000)⟩⟩, ⟨.polynomial 72, [22, 17, 62], ⟨135, true, (46703/100000)⟩⟩, ⟨.polynomial 65, [26, 64, 63], ⟨145, true, (141823/500000)⟩⟩, ⟨.polynomial 34, [64, 22, 15], ⟨158, true, (89939/200000)⟩⟩, ⟨.polynomial 49, [26, 47], ⟨17, true, (37613/250000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (37613/250000)⟩, ⟨158, true, (89939/200000)⟩, ⟨145, true, (141823/500000)⟩, ⟨135, true, (46703/100000)⟩, ⟨123, true, (392301/1000000)⟩, ⟨235, true, (489911/1000000)⟩, ⟨234, true, (95837/250000)⟩, ⟨68, false, (9121/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [42, 43], ⟨178, false, (189997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [62, 31, 35, 29, 14, 33], ⟨16, true, (22129/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [62, 72, 0, 30, 18, 74], ⟨346, true, (157163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [63, 73, 1, 31, 18, 6], ⟨356, true, (8017/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 74, 2, 32, 16, 77, 6], ⟨456, true, (190259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 75, 3, 33, 14, 28, 6], ⟨568, true, (265531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [20, 42, 45, 34, 17, 77, 50], ⟨468, true, (17083/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [63, 71, 46, 86, 62, 14], ⟨78, false, (149799/250000)⟩⟩]
def state35 : List Endpoint := [⟨78, false, (149799/250000)⟩, ⟨468, true, (17083/100000)⟩, ⟨568, true, (265531/1000000)⟩, ⟨456, true, (190259/1000000)⟩, ⟨356, true, (8017/40000)⟩, ⟨346, true, (157163/1000000)⟩, ⟨16, true, (22129/100000)⟩, ⟨178, false, (189997/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [64, 72, 47, 87, 24, 81, 5], ⟨347, true, (46749/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 73, 48, 88, 24, 5], ⟨357, true, (10701/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [66, 74, 49, 89, 23, 61, 80], ⟨137, false, (458917/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [67, 75, 50, 90, 23, 6], ⟨457, true, (50151/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 76, 51, 91, 23, 80, 5], ⟨478, true, (20597/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [69, 77, 52, 92, 22, 7], ⟨578, true, (183551/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,6, true⟩, [70, 78, 53, 93, 12, 63], ⟨167, false, (18557/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [71, 79, 54, 94, 92, 48], ⟨678, false, (59171/250000)⟩⟩]
def state36 : List Endpoint := [⟨678, false, (59171/250000)⟩, ⟨167, false, (18557/50000)⟩, ⟨578, true, (183551/1000000)⟩, ⟨478, true, (20597/125000)⟩, ⟨457, true, (50151/500000)⟩, ⟨137, false, (458917/1000000)⟩, ⟨357, true, (10701/62500)⟩, ⟨347, true, (46749/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [71, 10, 93, 50, 48, 24], ⟨16, true, (224011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [72, 11, 94, 51, 78, 40], ⟨356, false, (17621/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 53, 95, 57, 100, 55, 94], ⟨236, true, (70083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 16, 94, 0, 93, 22, 21], ⟨156, true, (157079/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 86, 87, 8, 36, 35, 33], ⟨37, true, (492383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 87, 88, 9, 39, 55, 4], ⟨67, true, (51179/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [72, 88, 89, 10, 33, 31, 30], ⟨78, true, (479789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [73, 89, 90, 11, 29, 28, 27], ⟨237, true, (201777/500000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (201777/500000)⟩, ⟨78, true, (479789/1000000)⟩, ⟨67, true, (51179/250000)⟩, ⟨37, true, (492383/1000000)⟩, ⟨156, true, (157079/500000)⟩, ⟨236, true, (70083/500000)⟩, ⟨356, false, (17621/50000)⟩, ⟨16, true, (224011/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨237, true, (201777/500000)⟩, ⟨78, true, (479789/1000000)⟩, ⟨67, true, (51179/250000)⟩, ⟨37, true, (492383/1000000)⟩, ⟨156, true, (157079/500000)⟩, ⟨356, false, (17621/50000)⟩, ⟨16, true, (224011/1000000)⟩, ⟨678, false, (59171/250000)⟩, ⟨167, false, (18557/50000)⟩, ⟨578, true, (183551/1000000)⟩, ⟨478, true, (20597/125000)⟩, ⟨457, true, (50151/500000)⟩, ⟨137, false, (458917/1000000)⟩, ⟨357, true, (10701/62500)⟩, ⟨347, true, (46749/250000)⟩, ⟨468, true, (17083/100000)⟩, ⟨568, true, (265531/1000000)⟩, ⟨456, true, (190259/1000000)⟩, ⟨356, true, (8017/40000)⟩, ⟨346, true, (157163/1000000)⟩, ⟨178, false, (189997/500000)⟩, ⟨17, true, (37613/250000)⟩, ⟨46, true, (74993/500000)⟩, ⟨168, true, (15891/100000)⟩, ⟨137, true, (101597/500000)⟩, ⟨358, true, (20891/200000)⟩, ⟨47, true, (5337/31250)⟩, ⟨36, true, (135397/1000000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨67, false, (13021/40000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 42, 44, 45, 47, 49, 52, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 46, 47, 11, 19, 18, 50], ⟨367, true, (122833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 47, 48, 12, 16, 17, 24], ⟨678, true, (561/3125)⟩⟩, ⟨.polynomial 67, [29, 24, 21], ⟨34, true, (221273/500000)⟩⟩, ⟨.polynomial 58, [6, 62, 16], ⟨35, true, (756599/1000000)⟩⟩, ⟨.polynomial 36, [31, 10, 54], ⟨13, true, (56551/125000)⟩⟩, ⟨.polynomial 59, [31, 64, 16], ⟨45, true, (182043/500000)⟩⟩, ⟨.polynomial 37, [28, 63, 21], ⟨48, true, (51727/125000)⟩⟩, ⟨.polynomial 0, [66, 9, 51], ⟨56, true, (97679/250000)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (97679/250000)⟩, ⟨48, true, (51727/125000)⟩, ⟨45, true, (182043/500000)⟩, ⟨13, true, (56551/125000)⟩, ⟨35, true, (756599/1000000)⟩, ⟨34, true, (221273/500000)⟩, ⟨678, true, (561/3125)⟩, ⟨367, true, (122833/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [43, 0, 65], ⟨568, false, (392707/1000000)⟩⟩, ⟨.polynomial 51, [68, 10, 18], ⟨58, true, (37817/50000)⟩⟩, ⟨.polynomial 73, [23, 34, 56], ⟨135, true, (46741/100000)⟩⟩, ⟨.polynomial 2, [7, 69, 6, 40, 50], ⟨15, true, (160421/1000000)⟩⟩, ⟨.polynomial 4, [74, 37, 8, 68, 44], ⟨38, true, (5321/50000)⟩⟩, ⟨.polynomial 6, [10, 63, 40, 65, 53], ⟨346, true, (78949/500000)⟩⟩, ⟨.polynomial 7, [10, 64, 41, 3, 54], ⟨356, true, (202659/1000000)⟩⟩, ⟨.polynomial 53, [4, 64, 40, 65, 20], ⟨138, true, (150909/1000000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (150909/1000000)⟩, ⟨356, true, (202659/1000000)⟩, ⟨346, true, (78949/500000)⟩, ⟨38, true, (5321/50000)⟩, ⟨15, true, (160421/1000000)⟩, ⟨135, true, (46741/100000)⟩, ⟨58, true, (37817/50000)⟩, ⟨568, false, (392707/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [10, 60, 75, 33, 52], ⟨457, true, (20157/200000)⟩⟩, ⟨.polynomial 43, [9, 66, 74, 2, 8], ⟨36, true, (140521/1000000)⟩⟩, ⟨.polynomial 44, [10, 41, 75, 22, 9], ⟨16, true, (116251/500000)⟩⟩, ⟨.polynomial 62, [22, 63, 78, 18, 49], ⟨357, true, (87881/500000)⟩⟩, ⟨.polynomial 68, [41, 30, 21, 67, 40], ⟨47, true, (22833/125000)⟩⟩, ⟨.polynomial 63, [80, 19, 22, 65, 51], ⟨578, true, (188359/1000000)⟩⟩, ⟨.polynomial 12, [9, 70, 12, 73, 59], ⟨358, true, (106983/1000000)⟩⟩, ⟨.polynomial 70, [75, 82, 70, 19, 37, 11, 61], ⟨137, true, (208139/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (208139/1000000)⟩, ⟨358, true, (106983/1000000)⟩, ⟨578, true, (188359/1000000)⟩, ⟨47, true, (22833/125000)⟩, ⟨357, true, (87881/500000)⟩, ⟨16, true, (116251/500000)⟩, ⟨36, true, (140521/1000000)⟩, ⟨457, true, (20157/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 45, [74, 14, 73, 12, 8, 16, 65], ⟨168, true, (41159/250000)⟩⟩, ⟨.polynomial 20, [86, 10, 80, 21, 85, 78, 57], ⟨46, true, (153119/1000000)⟩⟩, ⟨.polynomial 25, [74, 47, 16, 73, 19, 72, 64], ⟨178, true, (88997/500000)⟩⟩, ⟨.polynomial 26, [9, 1, 13], ⟨34, true, (225769/500000)⟩⟩, ⟨.polynomial 47, [69, 10, 20], ⟨356, false, (172381/500000)⟩⟩, ⟨.polynomial 64, [32, 88, 9], ⟨35, true, (152229/200000)⟩⟩, ⟨.polynomial 64, [71, 33, 10], ⟨57, false, (103927/500000)⟩⟩, ⟨.polynomial 64, [72, 90, 11], ⟨37, false, (607237/1000000)⟩⟩]
def state41 : List Endpoint := [⟨37, false, (607237/1000000)⟩, ⟨57, false, (103927/500000)⟩, ⟨35, true, (152229/200000)⟩, ⟨356, false, (172381/500000)⟩, ⟨34, true, (225769/500000)⟩, ⟨178, true, (88997/500000)⟩, ⟨46, true, (153119/1000000)⟩, ⟨168, true, (41159/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [14, 13, 82], ⟨13, true, (466023/1000000)⟩⟩, ⟨.polynomial 27, [12, 92, 16], ⟨45, true, (376449/1000000)⟩⟩, ⟨.polynomial 28, [8, 91, 49], ⟨48, true, (416949/1000000)⟩⟩, ⟨.polynomial 57, [94, 70, 13], ⟨78, false, (74383/125000)⟩⟩, ⟨.polynomial 57, [95, 37, 14], ⟨58, true, (190287/250000)⟩⟩, ⟨.polynomial 30, [18, 94, 12], ⟨18, true, (245069/500000)⟩⟩, ⟨.polynomial 71, [95, 2, 36], ⟨67, false, (20159/62500)⟩⟩, ⟨.polynomial 72, [19, 15, 85], ⟨135, true, (476901/1000000)⟩⟩]
def state42 : List Endpoint := [⟨135, true, (476901/1000000)⟩, ⟨67, false, (20159/62500)⟩, ⟨18, true, (245069/500000)⟩, ⟨58, true, (190287/250000)⟩, ⟨78, false, (74383/125000)⟩, ⟨48, true, (416949/1000000)⟩, ⟨45, true, (376449/1000000)⟩, ⟨13, true, (466023/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨135, true, (476901/1000000)⟩, ⟨67, false, (20159/62500)⟩, ⟨18, true, (245069/500000)⟩, ⟨58, true, (190287/250000)⟩, ⟨78, false, (74383/125000)⟩, ⟨48, true, (416949/1000000)⟩, ⟨45, true, (376449/1000000)⟩, ⟨13, true, (466023/1000000)⟩, ⟨37, false, (607237/1000000)⟩, ⟨57, false, (103927/500000)⟩, ⟨35, true, (152229/200000)⟩, ⟨356, false, (172381/500000)⟩, ⟨34, true, (225769/500000)⟩, ⟨178, true, (88997/500000)⟩, ⟨46, true, (153119/1000000)⟩, ⟨168, true, (41159/250000)⟩, ⟨137, true, (208139/1000000)⟩, ⟨358, true, (106983/1000000)⟩, ⟨578, true, (188359/1000000)⟩, ⟨47, true, (22833/125000)⟩, ⟨16, true, (116251/500000)⟩, ⟨36, true, (140521/1000000)⟩, ⟨457, true, (20157/200000)⟩, ⟨356, true, (202659/1000000)⟩, ⟨15, true, (160421/1000000)⟩, ⟨568, false, (392707/1000000)⟩, ⟨56, true, (97679/250000)⟩, ⟨678, true, (561/3125)⟩, ⟨367, true, (122833/1000000)⟩, ⟨237, true, (201777/500000)⟩, ⟨67, true, (51179/250000)⟩, ⟨678, false, (59171/250000)⟩, ⟨167, false, (18557/50000)⟩, ⟨478, true, (20597/125000)⟩, ⟨137, false, (458917/1000000)⟩, ⟨456, true, (190259/1000000)⟩, ⟨17, false, (123861/250000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 31, 32, 38, 39, 40, 42, 47, 48, 50, 52, 57, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [22, 54, 53], ⟨145, true, (57357/200000)⟩⟩, ⟨.polynomial 34, [54, 19, 14], ⟨158, true, (459353/1000000)⟩⟩, ⟨.polynomial 49, [22, 3], ⟨17, true, (31839/200000)⟩⟩, ⟨.polynomial 74, [38, 14], ⟨345, true, (126139/1000000)⟩⟩, ⟨.polynomial 66, [35, 36], ⟨178, false, (185721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [53, 28, 31, 26, 12, 29], ⟨16, true, (23359/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 63, 0, 27, 18, 65], ⟨346, true, (8139/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [54, 64, 1, 28, 17, 7], ⟨356, true, (104477/500000)⟩⟩]
def state43 : List Endpoint := [⟨356, true, (104477/500000)⟩, ⟨346, true, (8139/50000)⟩, ⟨16, true, (23359/100000)⟩, ⟨178, false, (185721/500000)⟩, ⟨345, true, (126139/1000000)⟩, ⟨17, true, (31839/200000)⟩, ⟨158, true, (459353/1000000)⟩, ⟨145, true, (57357/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 65, 2, 29, 14, 4, 7], ⟨456, true, (48917/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 66, 3, 30, 12, 26, 7], ⟨568, true, (68579/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 38, 40, 31, 15, 68, 43], ⟨468, true, (87569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,7, false⟩, [19, 39, 41, 32, 47, 45], ⟨167, false, (368479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [55, 63, 42, 77, 24, 8, 5], ⟨347, true, (191961/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 64, 43, 78, 23, 5], ⟨357, true, (176373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [57, 65, 44, 79, 20, 5], ⟨457, true, (6501/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [58, 66, 45, 80, 20, 70, 4], ⟨478, true, (16683/100000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (16683/100000)⟩, ⟨457, true, (6501/62500)⟩, ⟨357, true, (176373/1000000)⟩, ⟨347, true, (191961/1000000)⟩, ⟨167, false, (368479/1000000)⟩, ⟨468, true, (87569/500000)⟩, ⟨568, true, (68579/250000)⟩, ⟨456, true, (48917/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [59, 67, 46, 81, 79, 41], ⟨678, false, (233003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [59, 7, 80, 43, 41, 19], ⟨16, true, (23553/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [22, 45, 81, 48, 27, 60], ⟨56, false, (253767/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [23, 46, 82, 49, 87, 48, 81], ⟨236, true, (28307/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 13, 81, 0, 80, 20, 19], ⟨156, true, (79409/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 74, 75, 6, 33, 31, 28], ⟨37, true, (63523/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 75, 76, 7, 36, 48, 4], ⟨67, true, (105227/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 76, 77, 8, 28, 26, 25], ⟨78, true, (19641/40000)⟩⟩]
def state45 : List Endpoint := [⟨78, true, (19641/40000)⟩, ⟨67, true, (105227/500000)⟩, ⟨37, true, (63523/125000)⟩, ⟨156, true, (79409/250000)⟩, ⟨236, true, (28307/200000)⟩, ⟨56, false, (253767/500000)⟩, ⟨16, true, (23553/100000)⟩, ⟨678, false, (233003/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨78, true, (19641/40000)⟩, ⟨67, true, (105227/500000)⟩, ⟨37, true, (63523/125000)⟩, ⟨156, true, (79409/250000)⟩, ⟨56, false, (253767/500000)⟩, ⟨16, true, (23553/100000)⟩, ⟨678, false, (233003/1000000)⟩, ⟨478, true, (16683/100000)⟩, ⟨457, true, (6501/62500)⟩, ⟨357, true, (176373/1000000)⟩, ⟨347, true, (191961/1000000)⟩, ⟨167, false, (368479/1000000)⟩, ⟨468, true, (87569/500000)⟩, ⟨568, true, (68579/250000)⟩, ⟨456, true, (48917/250000)⟩, ⟨356, true, (104477/500000)⟩, ⟨346, true, (8139/50000)⟩, ⟨178, false, (185721/500000)⟩, ⟨17, true, (31839/200000)⟩, ⟨158, true, (459353/1000000)⟩, ⟨78, false, (74383/125000)⟩, ⟨356, false, (172381/500000)⟩, ⟨46, true, (153119/1000000)⟩, ⟨168, true, (41159/250000)⟩, ⟨137, true, (208139/1000000)⟩, ⟨358, true, (106983/1000000)⟩, ⟨578, true, (188359/1000000)⟩, ⟨47, true, (22833/125000)⟩, ⟨36, true, (140521/1000000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 28, 35, 38, 39, 40, 41, 42, 43, 45, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [30, 43, 44, 8, 16, 15, 47], ⟨367, true, (31323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 44, 45, 9, 13, 14, 24], ⟨678, true, (185531/1000000)⟩⟩, ⟨.polynomial 67, [30, 24, 18], ⟨34, true, (22821/50000)⟩⟩, ⟨.polynomial 58, [5, 57, 12], ⟨35, true, (777557/1000000)⟩⟩, ⟨.polynomial 58, [42, 58, 13], ⟨37, false, (303313/500000)⟩⟩, ⟨.polynomial 36, [33, 10, 52], ⟨13, true, (469051/1000000)⟩⟩, ⟨.polynomial 59, [33, 60, 14], ⟨45, true, (2373/6250)⟩⟩, ⟨.polynomial 37, [29, 59, 19], ⟨48, true, (421257/1000000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (421257/1000000)⟩, ⟨45, true, (2373/6250)⟩, ⟨13, true, (469051/1000000)⟩, ⟨37, false, (303313/500000)⟩, ⟨35, true, (777557/1000000)⟩, ⟨34, true, (22821/50000)⟩, ⟨678, true, (185531/1000000)⟩, ⟨367, true, (31323/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [62, 9, 49], ⟨56, true, (198227/500000)⟩⟩, ⟨.polynomial 38, [42, 0, 61], ⟨568, false, (386969/1000000)⟩⟩, ⟨.polynomial 51, [64, 10, 36], ⟨58, true, (24137/31250)⟩⟩, ⟨.polynomial 51, [44, 65, 11], ⟨578, false, (146199/500000)⟩⟩, ⟨.polynomial 52, [17, 64, 35], ⟨18, true, (246583/500000)⟩⟩, ⟨.polynomial 60, [33, 65, 11], ⟨67, false, (316533/1000000)⟩⟩, ⟨.polynomial 73, [23, 38, 57], ⟨135, true, (59689/125000)⟩⟩, ⟨.polynomial 2, [11, 68, 9, 44, 51], ⟨15, true, (82777/500000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (82777/500000)⟩, ⟨135, true, (59689/125000)⟩, ⟨67, false, (316533/1000000)⟩, ⟨18, true, (246583/500000)⟩, ⟨578, false, (146199/500000)⟩, ⟨58, true, (24137/31250)⟩, ⟨568, false, (386969/1000000)⟩, ⟨56, true, (198227/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 4, [73, 41, 12, 67, 47], ⟨38, true, (109323/1000000)⟩⟩, ⟨.polynomial 6, [14, 64, 45, 66, 54], ⟨346, true, (40867/250000)⟩⟩, ⟨.polynomial 7, [14, 65, 46, 3, 55], ⟨356, true, (211399/1000000)⟩⟩, ⟨.polynomial 53, [4, 65, 44, 66, 40], ⟨138, true, (39417/250000)⟩⟩, ⟨.polynomial 61, [13, 61, 74, 34, 24], ⟨457, true, (52713/500000)⟩⟩, ⟨.polynomial 43, [12, 67, 73, 2, 11], ⟨36, true, (36521/250000)⟩⟩, ⟨.polynomial 44, [13, 45, 74, 25, 12], ⟨16, true, (15313/62500)⟩⟩, ⟨.polynomial 62, [25, 64, 77, 22, 9], ⟨357, true, (4653/25000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (4653/25000)⟩, ⟨16, true, (15313/62500)⟩, ⟨36, true, (36521/250000)⟩, ⟨457, true, (52713/500000)⟩, ⟨138, true, (39417/250000)⟩, ⟨356, true, (211399/1000000)⟩, ⟨346, true, (40867/250000)⟩, ⟨38, true, (109323/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [42, 31, 24, 68, 41], ⟨47, true, (194441/1000000)⟩⟩, ⟨.polynomial 63, [79, 23, 25, 66, 13], ⟨67, true, (43037/200000)⟩⟩, ⟨.polynomial 63, [80, 24, 26, 67, 12], ⟨578, true, (198777/1000000)⟩⟩, ⟨.polynomial 12, [10, 72, 16, 75, 61], ⟨358, true, (109333/1000000)⟩⟩, ⟨.polynomial 75, [20, 47, 15, 73, 61], ⟨148, true, (273121/1000000)⟩⟩, ⟨.polynomial 70, [78, 83, 73, 25, 39, 13, 64], ⟨137, true, (213547/1000000)⟩⟩, ⟨.polynomial 45, [77, 19, 76, 14, 10, 21, 68], ⟨168, true, (42733/250000)⟩⟩, ⟨.polynomial 76, [75, 20, 38, 15, 2, 85, 66], ⟨178, true, (180943/1000000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (180943/1000000)⟩, ⟨168, true, (42733/250000)⟩, ⟨137, true, (213547/1000000)⟩, ⟨148, true, (273121/1000000)⟩, ⟨358, true, (109333/1000000)⟩, ⟨578, true, (198777/1000000)⟩, ⟨67, true, (43037/200000)⟩, ⟨47, true, (194441/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨178, true, (180943/1000000)⟩, ⟨168, true, (42733/250000)⟩, ⟨137, true, (213547/1000000)⟩, ⟨358, true, (109333/1000000)⟩, ⟨578, true, (198777/1000000)⟩, ⟨67, true, (43037/200000)⟩, ⟨47, true, (194441/1000000)⟩, ⟨357, true, (4653/25000)⟩, ⟨16, true, (15313/62500)⟩, ⟨36, true, (36521/250000)⟩, ⟨457, true, (52713/500000)⟩, ⟨356, true, (211399/1000000)⟩, ⟨346, true, (40867/250000)⟩, ⟨15, true, (82777/500000)⟩, ⟨58, true, (24137/31250)⟩, ⟨56, true, (198227/500000)⟩, ⟨48, true, (421257/1000000)⟩, ⟨37, false, (303313/500000)⟩, ⟨35, true, (777557/1000000)⟩, ⟨678, true, (185531/1000000)⟩, ⟨367, true, (31323/250000)⟩, ⟨78, true, (19641/40000)⟩, ⟨37, true, (63523/125000)⟩, ⟨678, false, (233003/1000000)⟩, ⟨478, true, (16683/100000)⟩, ⟨167, false, (368479/1000000)⟩, ⟨468, true, (87569/500000)⟩, ⟨456, true, (48917/250000)⟩, ⟨17, true, (31839/200000)⟩, ⟨78, false, (74383/125000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 21, 23, 24, 27, 28, 30, 31, 32, 34, 38, 39, 43, 44, 46, 50, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 77, [19, 13, 0, 15, 1, 54, 33], ⟨167, true, (67517/500000)⟩⟩, ⟨.polynomial 78, [46, 23, 4, 7, 49, 55, 30], ⟨345, true, (129681/1000000)⟩⟩, ⟨.polynomial 20, [58, 13, 52, 20, 57, 0, 33], ⟨46, true, (158321/1000000)⟩⟩, ⟨.polynomial 25, [48, 31, 17, 47, 19, 46, 38], ⟨178, true, (91169/500000)⟩⟩, ⟨.polynomial 79, [22, 23, 11, 56, 58, 50, 21], ⟨568, true, (280599/1000000)⟩⟩, ⟨.polynomial 26, [14, 2, 17], ⟨34, true, (467873/1000000)⟩⟩, ⟨.polynomial 47, [44, 15, 21], ⟨356, false, (333461/1000000)⟩⟩, ⟨.polynomial 64, [29, 61, 14], ⟨35, true, (98413/125000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (98413/125000)⟩, ⟨356, false, (333461/1000000)⟩, ⟨34, true, (467873/1000000)⟩, ⟨568, true, (280599/1000000)⟩, ⟨178, true, (91169/500000)⟩, ⟨46, true, (158321/1000000)⟩, ⟨345, true, (129681/1000000)⟩, ⟨167, true, (67517/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [46, 30, 15], ⟨57, false, (36339/200000)⟩⟩, ⟨.polynomial 64, [47, 63, 16], ⟨37, false, (596879/1000000)⟩⟩, ⟨.polynomial 48, [19, 18, 57], ⟨13, true, (121023/250000)⟩⟩, ⟨.polynomial 27, [17, 65, 21], ⟨45, true, (392867/1000000)⟩⟩, ⟨.polynomial 28, [9, 64, 38], ⟨48, true, (426459/1000000)⟩⟩, ⟨.polynomial 29, [67, 18, 54], ⟨56, true, (80237/200000)⟩⟩, ⟨.polynomial 56, [47, 66, 9], ⟨56, false, (62853/125000)⟩⟩, ⟨.polynomial 57, [69, 48, 19], ⟨78, false, (292323/500000)⟩⟩]
def state51 : List Endpoint := [⟨78, false, (292323/500000)⟩, ⟨56, false, (62853/125000)⟩, ⟨56, true, (80237/200000)⟩, ⟨48, true, (426459/1000000)⟩, ⟨45, true, (392867/1000000)⟩, ⟨13, true, (121023/250000)⟩, ⟨37, false, (596879/1000000)⟩, ⟨57, false, (36339/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [70, 37, 20], ⟨58, true, (391401/500000)⟩⟩, ⟨.polynomial 30, [25, 69, 18], ⟨18, true, (25447/50000)⟩⟩, ⟨.polynomial 71, [70, 2, 37], ⟨67, false, (61223/200000)⟩⟩, ⟨.polynomial 72, [26, 21, 62], ⟨135, true, (492667/1000000)⟩⟩, ⟨.polynomial 65, [30, 64, 63], ⟨145, true, (145713/500000)⟩⟩, ⟨.polynomial 34, [64, 25, 17], ⟨158, true, (94823/200000)⟩⟩, ⟨.polynomial 35, [62, 7], ⟨59, true, (70933/500000)⟩⟩, ⟨.polynomial 49, [31, 4], ⟨17, true, (171693/1000000)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (171693/1000000)⟩, ⟨59, true, (70933/500000)⟩, ⟨158, true, (94823/200000)⟩, ⟨145, true, (145713/500000)⟩, ⟨135, true, (492667/1000000)⟩, ⟨67, false, (61223/200000)⟩, ⟨18, true, (25447/50000)⟩, ⟨58, true, (391401/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [51, 17], ⟨345, true, (131887/1000000)⟩⟩, ⟨.polynomial 66, [48, 50], ⟨178, false, (182089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [64, 37, 12, 35, 15, 39], ⟨16, true, (249309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [65, 38, 13, 36, 65], ⟨356, false, (32873/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 75, 1, 37, 22, 77], ⟨346, true, (169007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [66, 76, 2, 38, 21, 9], ⟨356, true, (110079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 77, 3, 39, 18, 5, 9], ⟨456, true, (20403/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 78, 4, 40, 14, 34, 9], ⟨568, true, (28511/100000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (28511/100000)⟩, ⟨456, true, (20403/100000)⟩, ⟨356, true, (110079/500000)⟩, ⟨346, true, (169007/1000000)⟩, ⟨356, false, (32873/100000)⟩, ⟨16, true, (249309/1000000)⟩, ⟨178, false, (182089/500000)⟩, ⟨345, true, (131887/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [22, 52, 37, 41, 19, 80, 56], ⟨468, true, (90533/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [18, 74, 38, 87, 68, 30], ⟨47, false, (10137/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [19, 75, 39, 88, 26, 4], ⟨357, true, (37267/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [20, 76, 40, 89, 44, 7], ⟨367, false, (180111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [21, 77, 41, 90, 24, 5], ⟨457, true, (110399/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [22, 78, 42, 91, 24, 82, 4], ⟨478, true, (170963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [71, 6, 90, 24, 51, 20], ⟨16, true, (31317/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [23, 58, 91, 44, 30, 72], ⟨56, false, (487789/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, false, (487789/1000000)⟩, ⟨16, true, (31317/125000)⟩, ⟨478, true, (170963/1000000)⟩, ⟨457, true, (110399/1000000)⟩, ⟨367, false, (180111/1000000)⟩, ⟨357, true, (37267/200000)⟩, ⟨47, false, (10137/25000)⟩, ⟨468, true, (90533/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨56, false, (487789/1000000)⟩, ⟨16, true, (31317/125000)⟩, ⟨478, true, (170963/1000000)⟩, ⟨457, true, (110399/1000000)⟩, ⟨367, false, (180111/1000000)⟩, ⟨357, true, (37267/200000)⟩, ⟨47, false, (10137/25000)⟩, ⟨468, true, (90533/500000)⟩, ⟨568, true, (28511/100000)⟩, ⟨456, true, (20403/100000)⟩, ⟨356, true, (110079/500000)⟩, ⟨346, true, (169007/1000000)⟩, ⟨356, false, (32873/100000)⟩, ⟨178, false, (182089/500000)⟩, ⟨345, true, (131887/1000000)⟩, ⟨17, true, (171693/1000000)⟩, ⟨59, true, (70933/500000)⟩, ⟨18, true, (25447/50000)⟩, ⟨58, true, (391401/500000)⟩, ⟨78, false, (292323/500000)⟩, ⟨56, true, (80237/200000)⟩, ⟨48, true, (426459/1000000)⟩, ⟨13, true, (121023/250000)⟩, ⟨35, true, (98413/125000)⟩, ⟨34, true, (467873/1000000)⟩, ⟨46, true, (158321/1000000)⟩, ⟨167, true, (67517/500000)⟩, ⟨168, true, (42733/250000)⟩, ⟨137, true, (213547/1000000)⟩, ⟨358, true, (109333/1000000)⟩, ⟨578, true, (198777/1000000)⟩, ⟨47, true, (194441/1000000)⟩, ⟨36, true, (36521/250000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨69, false, (236824325133/500000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 22, 23, 24, 26, 27, 29, 32, 34, 37, 39, 41, 42, 43, 44, 46, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 46, 47, 3, 24, 23, 22], ⟨37, true, (263379/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 47, 48, 4, 26, 21, 2], ⟨67, true, (219579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [35, 48, 49, 5, 23, 20, 19], ⟨78, true, (252719/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [36, 49, 50, 6, 14, 13, 53], ⟨367, true, (128323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 50, 51, 7, 11, 12, 31], ⟨678, true, (38509/200000)⟩⟩, ⟨.polynomial 67, [37, 30, 16], ⟨34, true, (118353/250000)⟩⟩, ⟨.polynomial 58, [5, 63, 11], ⟨35, true, (806093/1000000)⟩⟩, ⟨.polynomial 58, [48, 64, 12], ⟨37, false, (74583/125000)⟩⟩]
def state55 : List Endpoint := [⟨37, false, (74583/125000)⟩, ⟨35, true, (806093/1000000)⟩, ⟨34, true, (118353/250000)⟩, ⟨678, true, (38509/200000)⟩, ⟨367, true, (128323/1000000)⟩, ⟨78, true, (252719/500000)⟩, ⟨67, true, (219579/1000000)⟩, ⟨37, true, (263379/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [49, 7, 65], ⟨357, false, (256241/1000000)⟩⟩, ⟨.polynomial 36, [41, 10, 59], ⟨13, true, (24481/50000)⟩⟩, ⟨.polynomial 59, [41, 67, 13], ⟨45, true, (4973/12500)⟩⟩, ⟨.polynomial 37, [36, 66, 18], ⟨48, true, (432387/1000000)⟩⟩, ⟨.polynomial 0, [69, 10, 56], ⟨56, true, (405579/1000000)⟩⟩, ⟨.polynomial 38, [49, 0, 68], ⟨568, false, (94461/250000)⟩⟩, ⟨.polynomial 51, [71, 11, 44], ⟨58, true, (159443/200000)⟩⟩, ⟨.polynomial 52, [16, 70, 42], ⟨18, true, (128617/250000)⟩⟩]
def state56 : List Endpoint := [⟨18, true, (128617/250000)⟩, ⟨58, true, (159443/200000)⟩, ⟨568, false, (94461/250000)⟩, ⟨56, true, (405579/1000000)⟩, ⟨48, true, (432387/1000000)⟩, ⟨45, true, (4973/12500)⟩, ⟨13, true, (24481/50000)⟩, ⟨357, false, (256241/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [35, 71, 11], ⟨67, false, (299101/1000000)⟩⟩, ⟨.polynomial 73, [22, 45, 63], ⟨135, true, (246441/500000)⟩⟩, ⟨.polynomial 2, [11, 74, 8, 34, 57], ⟨15, true, (173589/1000000)⟩⟩, ⟨.polynomial 4, [79, 48, 12, 73, 53], ⟨38, true, (5657/50000)⟩⟩, ⟨.polynomial 5, [13, 71, 0, 34, 62], ⟨358, true, (109347/1000000)⟩⟩, ⟨.polynomial 6, [15, 71, 53, 73, 61], ⟨346, true, (42447/250000)⟩⟩, ⟨.polynomial 7, [15, 72, 54, 4, 62], ⟨356, true, (27857/125000)⟩⟩, ⟨.polynomial 53, [5, 72, 2, 73, 35], ⟨138, true, (85187/500000)⟩⟩]
def state57 : List Endpoint := [⟨138, true, (85187/500000)⟩, ⟨356, true, (27857/125000)⟩, ⟨346, true, (42447/250000)⟩, ⟨358, true, (109347/1000000)⟩, ⟨38, true, (5657/50000)⟩, ⟨15, true, (173589/1000000)⟩, ⟨135, true, (246441/500000)⟩, ⟨67, false, (299101/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [13, 68, 81, 33, 24], ⟨457, true, (459/4000)⟩⟩, ⟨.polynomial 43, [12, 74, 80, 2, 11], ⟨36, true, (77339/500000)⟩⟩, ⟨.polynomial 80, [61, 38, 0, 69, 13], ⟨369, false, (138749/500000)⟩⟩, ⟨.polynomial 62, [26, 71, 84, 23, 18], ⟨67, true, (118877/500000)⟩⟩, ⟨.polynomial 62, [27, 72, 85, 24, 11], ⟨357, true, (40737/200000)⟩⟩, ⟨.polynomial 68, [44, 31, 26, 76, 42], ⟨47, true, (104837/500000)⟩⟩, ⟨.polynomial 68, [45, 32, 27, 77, 36], ⟨178, true, (188317/1000000)⟩⟩, ⟨.polynomial 81, [88, 57, 46, 75, 14], ⟨157, true, (95371/1000000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (95371/1000000)⟩, ⟨178, true, (188317/1000000)⟩, ⟨47, true, (104837/500000)⟩, ⟨357, true, (40737/200000)⟩, ⟨67, true, (118877/500000)⟩, ⟨369, false, (138749/500000)⟩, ⟨36, true, (77339/500000)⟩, ⟨457, true, (459/4000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨157, true, (95371/1000000)⟩, ⟨178, true, (188317/1000000)⟩, ⟨47, true, (104837/500000)⟩, ⟨357, true, (40737/200000)⟩, ⟨67, true, (118877/500000)⟩, ⟨369, false, (138749/500000)⟩, ⟨36, true, (77339/500000)⟩, ⟨457, true, (459/4000)⟩, ⟨138, true, (85187/500000)⟩, ⟨346, true, (42447/250000)⟩, ⟨38, true, (5657/50000)⟩, ⟨15, true, (173589/1000000)⟩, ⟨135, true, (246441/500000)⟩, ⟨67, false, (299101/1000000)⟩, ⟨18, true, (128617/250000)⟩, ⟨58, true, (159443/200000)⟩, ⟨568, false, (94461/250000)⟩, ⟨56, true, (405579/1000000)⟩, ⟨48, true, (432387/1000000)⟩, ⟨45, true, (4973/12500)⟩, ⟨357, false, (256241/1000000)⟩, ⟨37, false, (74583/125000)⟩, ⟨35, true, (806093/1000000)⟩, ⟨678, true, (38509/200000)⟩, ⟨367, true, (128323/1000000)⟩, ⟨78, true, (252719/500000)⟩, ⟨37, true, (263379/500000)⟩, ⟨478, true, (170963/1000000)⟩, ⟨367, false, (180111/1000000)⟩, ⟨468, true, (90533/500000)⟩, ⟨456, true, (20403/100000)⟩, ⟨17, true, (171693/1000000)⟩, ⟨59, true, (70933/500000)⟩, ⟨78, false, (292323/500000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (16442231803/100000000000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 34, 36, 39, 41, 47, 48, 51, 65, 66, 68, 69, 70, 72, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [52, 23, 25, 41, 13], ⟨578, true, (8681/40000)⟩⟩, ⟨.polynomial 12, [11, 45, 16, 48, 38], ⟨358, true, (22577/200000)⟩⟩, ⟨.polynomial 82, [20, 3, 16, 29, 35], ⟨148, true, (57943/200000)⟩⟩, ⟨.polynomial 13, [51, 20, 49, 22, 12, 14, 43], ⟨146, true, (14561/50000)⟩⟩, ⟨.polynomial 45, [50, 19, 49, 15, 12, 21, 44], ⟨168, true, (90973/500000)⟩⟩, ⟨.polynomial 76, [48, 20, 32, 16, 2, 57, 43], ⟨178, true, (189509/1000000)⟩⟩, ⟨.polynomial 77, [29, 17, 0, 23, 1, 58, 42], ⟨167, true, (145141/1000000)⟩⟩, ⟨.polynomial 78, [51, 33, 5, 9, 54, 59, 40], ⟨345, true, (139069/1000000)⟩⟩]
def state59 : List Endpoint := [⟨345, true, (139069/1000000)⟩, ⟨167, true, (145141/1000000)⟩, ⟨178, true, (189509/1000000)⟩, ⟨168, true, (90973/500000)⟩, ⟨146, true, (14561/50000)⟩, ⟨148, true, (57943/200000)⟩, ⟨358, true, (22577/200000)⟩, ⟨578, true, (8681/40000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 83, [49, 18, 32, 23, 11, 58, 41], ⟨356, true, (7043/31250)⟩⟩, ⟨.polynomial 20, [63, 0, 58, 31, 62, 1, 44], ⟨46, true, (83031/500000)⟩⟩, ⟨.polynomial 55, [27, 18, 60, 22, 25, 56, 26], ⟨13, true, (100083/200000)⟩⟩, ⟨.polynomial 84, [30, 56, 55, 17, 29, 2, 47], ⟨346, true, (169819/1000000)⟩⟩, ⟨.polynomial 85, [55, 18, 43, 0, 14, 58, 40], ⟨14, true, (175007/500000)⟩⟩, ⟨.polynomial 86, [55, 19, 64, 4, 45, 59, 18], ⟨15, true, (87457/500000)⟩⟩, ⟨.polynomial 23, [31, 57, 55, 1, 66, 10, 27], ⟨145, true, (325487/1000000)⟩⟩, ⟨.polynomial 87, [4, 56, 61, 67, 21, 15, 35], ⟨16, true, (272943/1000000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (272943/1000000)⟩, ⟨145, true, (325487/1000000)⟩, ⟨15, true, (87457/500000)⟩, ⟨14, true, (175007/500000)⟩, ⟨346, true, (169819/1000000)⟩, ⟨13, true, (100083/200000)⟩, ⟨46, true, (83031/500000)⟩, ⟨356, true, (7043/31250)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨16, true, (272943/1000000)⟩, ⟨145, true, (325487/1000000)⟩, ⟨15, true, (87457/500000)⟩, ⟨46, true, (83031/500000)⟩, ⟨356, true, (7043/31250)⟩, ⟨167, true, (145141/1000000)⟩, ⟨168, true, (90973/500000)⟩, ⟨578, true, (8681/40000)⟩, ⟨157, true, (95371/1000000)⟩, ⟨47, true, (104837/500000)⟩, ⟨357, true, (40737/200000)⟩, ⟨67, true, (118877/500000)⟩, ⟨36, true, (77339/500000)⟩, ⟨457, true, (459/4000)⟩, ⟨56, true, (405579/1000000)⟩, ⟨37, false, (74583/125000)⟩, ⟨35, true, (806093/1000000)⟩, ⟨678, true, (38509/200000)⟩, ⟨367, true, (128323/1000000)⟩, ⟨37, true, (263379/500000)⟩, ⟨468, true, (90533/500000)⟩, ⟨456, true, (20403/100000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 6, 7, 9, 11, 15, 16, 18, 19, 20, 22, 23, 33, 37, 38, 39, 40, 42, 45, 46, 50, 52, 55, 56, 57, 59, 60, 61, 62, 63, 66, 68] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 79, [16, 17, 10, 32, 33, 29, 15], ⟨568, true, (306371/1000000)⟩⟩, ⟨.polynomial 47, [26, 13, 15], ⟨356, false, (157871/500000)⟩⟩, ⟨.polynomial 64, [27, 35, 12], ⟨37, false, (289657/500000)⟩⟩, ⟨.polynomial 48, [15, 3, 33], ⟨13, true, (520621/1000000)⟩⟩, ⟨.polynomial 27, [13, 37, 17], ⟨45, true, (26089/62500)⟩⟩, ⟨.polynomial 28, [8, 37, 25], ⟨48, true, (6877/15625)⟩⟩, ⟨.polynomial 29, [39, 17, 32], ⟨56, true, (211877/500000)⟩⟩, ⟨.polynomial 56, [30, 39, 6], ⟨56, false, (119263/250000)⟩⟩]
def state61 : List Endpoint := [⟨56, false, (119263/250000)⟩, ⟨56, true, (211877/500000)⟩, ⟨48, true, (6877/15625)⟩, ⟨45, true, (26089/62500)⟩, ⟨13, true, (520621/1000000)⟩, ⟨37, false, (289657/500000)⟩, ⟨356, false, (157871/500000)⟩, ⟨568, true, (306371/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [1, 40, 7], ⟨58, true, (1317/1600)⟩⟩, ⟨.polynomial 56, [2, 32, 41], ⟨568, false, (359669/1000000)⟩⟩, ⟨.polynomial 57, [43, 33, 17], ⟨78, false, (283199/500000)⟩⟩, ⟨.polynomial 71, [22, 0, 28], ⟨68, false, (136099/1000000)⟩⟩, ⟨.polynomial 88, [20, 38, 17], ⟨156, true, (41689/125000)⟩⟩, ⟨.polynomial 74, [34, 11], ⟨345, true, (141057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [39, 18, 7, 26, 10, 16], ⟨16, true, (282729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [40, 25, 48, 34, 9, 46, 43], ⟨478, true, (173713/1000000)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (173713/1000000)⟩, ⟨16, true, (282729/1000000)⟩, ⟨345, true, (141057/1000000)⟩, ⟨156, true, (41689/125000)⟩, ⟨68, false, (136099/1000000)⟩, ⟨78, false, (283199/500000)⟩, ⟨568, false, (359669/1000000)⟩, ⟨58, true, (1317/1600)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 46, 1, 28, 11, 2, 17], ⟨456, true, (223287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 35, 28, 29, 11, 48, 1], ⟨468, true, (95721/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [10, 44, 29, 51, 41, 6], ⟨78, false, (280621/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [11, 45, 30, 52, 14, 2], ⟨457, true, (15613/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [12, 46, 31, 53, 22, 7], ⟨157, true, (24779/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 47, 32, 54, 12, 20], ⟨578, true, (6881/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [14, 48, 33, 55, 54, 12], ⟨678, false, (100653/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [4, 40, 55, 34, 14, 1], ⟨568, true, (2551/8000)⟩⟩]
def state63 : List Endpoint := [⟨568, true, (2551/8000)⟩, ⟨678, false, (100653/500000)⟩, ⟨578, true, (6881/31250)⟩, ⟨157, true, (24779/250000)⟩, ⟨457, true, (15613/125000)⟩, ⟨78, false, (280621/500000)⟩, ⟨468, true, (95721/500000)⟩, ⟨456, true, (223287/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨568, true, (2551/8000)⟩, ⟨678, false, (100653/500000)⟩, ⟨157, true, (24779/250000)⟩, ⟨457, true, (15613/125000)⟩, ⟨468, true, (95721/500000)⟩, ⟨168, true, (90973/500000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 4, 6, 30, 46, 51] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [6, 2, 7, 3, 4, 0, 5], ⟨678, true, (25939/125000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (25939/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 0) (u := 2) (low := (25939/125000)) (high := (100653/500000))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmm
